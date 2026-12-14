package scalean.reader

import scala.util.{Try, Using}

class AheadSuite extends munit.FunSuite:
  // Several full batches followed by a partial one.
  private val many = 10_000

  // Simulate an input iterator that throws after yielding its valid prefix.
  private def broken: Int = throw IllegalStateException("no more") // scalafix:ok

  test("a large worker limit cannot make a nonempty input look empty"):
    Using.resource(Ahead(Int.MaxValue)): ahead =>
      assertEquals(ahead.map(Iterator(1))(identity).toList, List(1))

  for threads <- List(1, 4) do
    test(s"gives what a map gives, in the same order, on $threads threads"):
      Using.resource(Ahead(threads)): ahead =>
        for size <- List(0, 1, many) do
          val items = List.range(0, size)
          assertEquals(ahead.map(items.iterator)(_ * 2).toList, items.map(_ * 2))

    test(s"fails where the items fail, after all that came before, on $threads threads"):
      Using.resource(Ahead(threads)): ahead =>
        for size <- List(0, 1, many) do
          val items = Iterator.range(0, size) ++ Iterator.continually(broken)
          val results = ahead.map(items)(_ + 1)
          assertEquals(results.take(size).toList, List.range(1, size + 1))
          assert(Try(results.hasNext).isFailure)

    test(s"takes no more of the items than a bounded lead, on $threads threads"):
      Using.resource(Ahead(threads)): ahead =>
        var taken = 0
        val items = Iterator.continually { taken += 1; taken }
        assertEquals(ahead.map(items)(identity).next(), 1)
        assert(taken < 100_000, s"took $taken items for the first")
  end for
end AheadSuite
