package scalean.reader

import java.util.concurrent.{Callable, Executors, Future}

import scala.annotation.tailrec
import scala.collection.mutable
import scala.util.{Success, Try}

import scalean.kernel.Env

/** A worker pool for parsing batches ahead of the reader. Workers request a large stack because the
  * parser's stack use grows with the depth of the JSON record.
  */
final class Ahead(threads: Int) extends AutoCloseable:
  private val pool = Executors.newFixedThreadPool(
    threads,
    Thread.ofPlatform.name("scalean-parse").stackSize(Env.stackBytes).unstarted(_)
  )

  /** Like `items.map(f)`, with bounded read-ahead. If the input iterator throws, deliver all
    * preceding results before propagating the exception.
    *
    * Workers call `f` concurrently. It must return failures as values. The resulting iterator has a
    * single consumer.
    */
  def map[A, B](items: Iterator[A])(f: A => B): Iterator[B] = new Iterator[B]:
    private val underway = mutable.Queue.empty[Future[Vector[B]]]
    private var ready = Iterator.empty[B]

    /** Save an input failure until the consumer has drained the batches already submitted. */
    private var taking: Try[Unit] = Success(())

    def hasNext: Boolean =
      if !ready.hasNext then
        startBatches()
        if underway.nonEmpty then ready = underway.dequeue().get.iterator
        else taking.get
      ready.hasNext

    def next(): B = if hasNext then ready.next() else Iterator.empty.next()

    @tailrec private def startBatches(): Unit =
      if taking.isSuccess && underway.size < Ahead.lead.toLong * threads then
        val batch = nextBatch()
        if batch.nonEmpty then
          val work: Callable[Vector[B]] = () => batch.map(f)
          underway.enqueue(pool.submit(work))
          startBatches()

    private def nextBatch(): Vector[A] =
      val batch = Vector.newBuilder[A]
      taking = Try:
        var taken = 0
        while taken < Ahead.batchSize && items.hasNext do
          batch += items.next()
          taken += 1
      batch.result()

  def close(): Unit = pool.shutdownNow(): Unit
end Ahead

object Ahead:
  /** Batch small records to amortise the cost of submitting a task. */
  private val batchSize = 1024

  /** Allow one batch in progress and one queued per worker. */
  private val lead = 2
