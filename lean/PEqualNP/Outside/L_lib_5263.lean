import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PEqualNP.Outside.L_lib_5263_aux

abbrev Point := Fin 6 → Bool
abbrev Eqn := List Nat × Nat
def R : Finset Point := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat))
def part (f : Bool) : Finset Point := R.filter (fun p => (p 0 == p 3) == f)
def equations : Bool → List Eqn
  | false => [([1, 3, 3, 3, 1, 3], 1), ([0, 1, 1, 0, 3, 3], 0)]
  | true => [([1, 3, 3, 1, 3, 1], 2), ([0, 1, 1, 0, 3, 3], 0)]
def bit (v : Bool) : ZMod 4 := if v then 1 else 0
def weight (e : Eqn) (i : Fin 6) : ZMod 4 := (e.1.getD i.val 0 : Nat)
def dot (e : Eqn) (x : Point) : ZMod 4 := ∑ k, weight e k * bit (x k)
def good (f : Bool) (x : Point) : Prop := ∀ e ∈ equations f, dot e x = (e.2 : ZMod 4)
instance (f : Bool) (x : Point) : Decidable (good f x) := by unfold good; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checked : ∀ f x, x ∈ part f ↔ good f x := by
  simp only [part,R,Finset.mem_filter,Finset.mem_univ,true_and]
  decide +kernel

theorem preserved (f : Bool) (c : Point → ZMod 4) (x : Point)
    (h : (∑ y ∈ part f, c y) = 1)
    (hc : ∀ k, (∑ y ∈ part f, c y * bit (y k)) = bit (x k)) : good f x := by
  intro e he
  unfold dot
  calc
    _ = ∑ k, ∑ y ∈ part f, c y * (weight e k * bit (y k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← hc k,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ac_rfl
    _ = ∑ y ∈ part f, ∑ k, c y * (weight e k * bit (y k)) := Finset.sum_comm
    _ = ∑ y ∈ part f, c y * (e.2 : ZMod 4) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← Finset.mul_sum]
      exact congrArg (fun a => c y * a) ((checked f y).mp hy e he)
    _ = _ := by rw [← Finset.sum_mul,h,one_mul]

end PEqualNP.Outside.L_lib_5263_aux

open PEqualNP.Outside.L_lib_5263_aux

theorem PEqualNP.Outside.L_lib_5263 : let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k) := by
  refine ⟨0,3,by decide,?_⟩
  intro f
  change ∀ x : Point, x ∈ part f ↔ ∃ c : Point → ZMod 4, (∑ y ∈ part f, c y) = 1 ∧
    ∀ k : Fin 6, (∑ y ∈ part f, c y * bit (y k)) = bit (x k)
  intro x
  constructor
  · intro hx
    refine ⟨fun y => if y=x then 1 else 0, ?_, ?_⟩
    · simp [hx]
    · intro k
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',hx,ite_true]
  · rintro ⟨c,h,hc⟩
    exact (checked f x).mpr (preserved f c x h hc)
