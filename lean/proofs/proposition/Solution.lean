-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.VincularStack.VincularStackThree

open D5.S3.Combinatorics.VincularStack
open VincularStackThreeDefs (Contains312 Push Process SC sortable claim)

private theorem zhaoPush_eq (adj31 adj12 : Bool) (x : ℕ) (stack : List ℕ) :
    zhaoPush adj31 adj12 x stack = Push adj31 adj12 x stack := by
  induction stack with
  | nil => rfl
  | cons top rest ih =>
    by_cases h : ZhaoContains312 adj31 adj12 (x :: top :: rest)
    · have hup : Contains312 adj31 adj12 (x :: top :: rest) := h
      simp only [zhaoPush, Push, ite_eq_left h, ite_eq_left hup, ih]
    · have hup : ¬ Contains312 adj31 adj12 (x :: top :: rest) := h
      simp only [zhaoPush, Push, ite_eq_right h, ite_eq_right hup]

private theorem zhaoProcess_eq (adj31 adj12 : Bool) (input stack : List ℕ) :
    zhaoProcess adj31 adj12 input stack = Process adj31 adj12 input stack := by
  induction input generalizing stack with
  | nil => rfl
  | cons x rest ih =>
    simp only [zhaoProcess, Process, zhaoPush_eq, ih]

private theorem zhaoSC_eq (adj31 adj12 : Bool) (input : List ℕ) :
    zhaoSC adj31 adj12 input = SC adj31 adj12 input :=
  zhaoProcess_eq adj31 adj12 input []

private theorem zhaoSortingClass_eq (adj31 adj12 : Bool) (n : ℕ) :
    zhaoSortingClass adj31 adj12 n = sortable adj31 adj12 n := by
  simp only [zhaoSortingClass, sortable, zhaoSC_eq]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, zhaoSortingClass_eq, zhaoSC_eq]
    using VincularStackThree.result
