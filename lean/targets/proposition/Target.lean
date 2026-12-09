import Mathlib.Data.Set.Card

/-- The stack is read from top to bottom. The two flags require adjacency of the
entries playing `3, 1` and `1, 2`, respectively. -/
def ZhaoContains312 (adj31 adj12 : Bool) (stack : List ℕ) : Prop :=
  ∃ i < stack.length, ∃ j < stack.length, ∃ k < stack.length,
    i < j ∧ j < k ∧ stack.getD j 0 < stack.getD k 0 ∧
      stack.getD k 0 < stack.getD i 0 ∧
      (adj31 = true → j = i + 1) ∧ (adj12 = true → k = j + 1)

instance (adj31 adj12 : Bool) (stack : List ℕ) :
    Decidable (ZhaoContains312 adj31 adj12 stack) := by
  unfold ZhaoContains312
  infer_instance

/-- A classical `231` occurrence, with its smallest entry in the last position. -/
def ZhaoContains231 (word : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < word.length ∧
    word.getD k 0 < word.getD i 0 ∧ word.getD i 0 < word.getD j 0

/-- Try to push `x`. When the push is forbidden, pop the top and try again.
Return the popped entries in output order and the new stack with its top first. -/
def zhaoPush (adj31 adj12 : Bool) (x : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [x])
  | top :: rest =>
    if ZhaoContains312 adj31 adj12 (x :: top :: rest) then
      let result := zhaoPush adj31 adj12 x rest
      (top :: result.1, result.2)
    else ([], x :: top :: rest)

/-- Read the input from left to right, then pop the remaining stack. -/
def zhaoProcess (adj31 adj12 : Bool) : List ℕ → List ℕ → List ℕ
  | [], stack => stack
  | x :: input, stack =>
    let result := zhaoPush adj31 adj12 x stack
    result.1 ++ zhaoProcess adj31 adj12 input result.2

def zhaoSC (adj31 adj12 : Bool) (input : List ℕ) : List ℕ :=
  zhaoProcess adj31 adj12 input []

/-- The sorting class consists of permutations of `1, …, n` whose output avoids `231`. -/
def zhaoSortingClass (adj31 adj12 : Bool) (n : ℕ) : Set (List ℕ) :=
  {input | input.Perm (List.range' 1 n) ∧ ¬ ZhaoContains231 (zhaoSC adj31 adj12 input)}

/-- William Zhao, arXiv:2410.17057v1, Conjecture 5.1.
The flags for `312`, `31-2`, and `3-12` are `(false, false)`, `(true, false)`,
and `(false, true)`. Both chains of equalities are expressed with `312` on the left. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    zhaoSortingClass false false n = zhaoSortingClass true false n ∧
    zhaoSortingClass false false n = zhaoSortingClass false true n ∧
    ∀ input ∈ zhaoSortingClass false false n,
      zhaoSC false false input = zhaoSC true false input ∧
      zhaoSC false false input = zhaoSC false true input
