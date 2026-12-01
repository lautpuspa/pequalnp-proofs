import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_604

open scoped BigOperators
variable {E A : Type} [DecidableEq E]
variable (B : Finset A) (hit : E → A → Bool)

def pin (e : E) (f : A → ℤ) (a : A) : ℤ := if hit e a then f a else 0
def total (P : Finset E) (f : A → ℤ) : ℤ :=
  ∑ a ∈ B, if ∀ e ∈ P, hit e a = true then f a else 0

def Good (m : ℤ) (d : ℕ) (f : A → ℤ) := ∀ P : Finset E,
  m ∣ (2 : ℤ) ^ (P.card - d) * total B hit P f

def oddOn (U : Finset E) (a : A) : Bool :=
  decide ((U.filter (fun e => hit e a = true)).card % 2 = 1)
def signed (U : Finset E) (f : A → ℤ) (a : A) := if oddOn hit U a then -f a else f a
def reply (U : Finset E) (b : Bool) (f : A → ℤ) (a : A) := if oddOn hit U a = b then f a else 0

theorem total_pin (P : Finset E) (e : E) (f : A → ℤ) :
    total B hit P (pin hit e f) = total B hit (insert e P) f := by
  unfold total
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : hit e a = true <;> simp [pin,ha]

theorem total_add (P : Finset E) (f g : A → ℤ) :
    total B hit P (fun a => f a + g a) = total B hit P f + total B hit P g := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

theorem total_neg (P : Finset E) (f : A → ℤ) :
    total B hit P (fun a => -f a) = -total B hit P f := by
  unfold total
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

theorem total_double (P : Finset E) (f : A → ℤ) :
    total B hit P (fun a => 2 * f a) = 2 * total B hit P f := by
  simp_rw [two_mul,total_add]

theorem lift_exp {m x : ℤ} {i j : ℕ} (hij : i ≤ j) (h : m ∣ (2 : ℤ)^i*x) :
    m ∣ (2 : ℤ)^j*x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  convert dvd_mul_of_dvd_right h ((2 : ℤ)^k) using 1 <;> ring

theorem good_add {m d f g} (hf : Good B hit m d f) (hg : Good B hit m d g) :
    Good B hit m d (fun a => f a + g a) := by
  intro P
  rw [total_add,mul_add]
  exact dvd_add (hf P) (hg P)

theorem good_neg {m d f} (hf : Good B hit m d f) :
    Good B hit m d (fun a => -f a) := by
  intro P
  rw [total_neg,mul_neg]
  exact dvd_neg.mpr (hf P)

theorem good_zero (m : ℤ) (d : ℕ) : Good B hit m d (fun _ => 0) := by
  intro P
  simp [total]

theorem good_weaken {m d f} (hf : Good B hit m (d+1) f) : Good B hit m d f := by
  intro P
  exact lift_exp (by omega) (hf P)

theorem good_pin {m d f} (hf : Good B hit m (d+1) f) (e : E) : Good B hit m d (pin hit e f) := by
  intro P
  rw [total_pin]
  have hc := Finset.card_insert_le e P
  exact lift_exp (by omega) (hf (insert e P))

theorem good_double_pin {m d f} (hf : Good B hit m d f) (e : E) :
    Good B hit m d (fun a => 2 * pin hit e f a) := by
  intro P
  rw [total_double,total_pin,← mul_assoc,← pow_succ]
  have hc := Finset.card_insert_le e P
  exact lift_exp (by omega) (hf (insert e P))

theorem odd_insert {e : E} {U : Finset E} (he : e ∉ U) (a : A) :
    oddOn hit (insert e U) a = (if hit e a then !(oddOn hit U a) else oddOn hit U a) := by
  unfold oddOn
  rw [Finset.filter_insert]
  by_cases h : hit e a = true
  · simp only [h,ite_true]
    rw [Finset.card_insert_of_notMem (fun he' => he (Finset.mem_of_mem_filter _ he'))]
    generalize (U.filter (fun e => hit e a = true)).card = k
    by_cases h1 : k % 2 = 1
    · have : (k + 1) % 2 ≠ 1 := by omega
      simp [h1,this]
    · have : (k + 1) % 2 = 1 := by omega
      simp [h1,this]
  · simp [h]

theorem good_sign {m d f} (hf : Good B hit m d f) (Z : Finset E) :
    Good B hit m d (signed hit Z f) := by
  induction Z using Finset.induction_on with
  | empty =>
    have he : signed hit ∅ f = f := by funext a; simp [signed,oddOn]
    rw [he]
    exact hf
  | @insert e Z he ih =>
    have eqn : signed hit (insert e Z) f =
        fun a => signed hit Z f a + -(2 * pin hit e (signed hit Z f) a) := by
      funext a
      simp only [signed,pin,odd_insert hit he]
      cases hit e a <;> cases oddOn hit Z a <;> simp <;> ring
    rw [eqn]
    exact good_add B hit ih (good_neg B hit (good_double_pin B hit ih e))

theorem good_reply {m d f} (hf : Good B hit m (d+1) f) (U : Finset E) (b : Bool) :
    Good B hit m d (reply hit U b f) := by
  induction U using Finset.induction_on with
  | empty =>
    cases b
    · have he : reply hit ∅ false f = f := by funext a; simp [reply,oddOn]
      rw [he]
      exact good_weaken B hit hf
    · have he : reply hit ∅ true f = fun _ => 0 := by funext a; simp [reply,oddOn]
      rw [he]
      exact good_zero B hit m d
  | @insert e U he ih =>
    have eqn : reply hit (insert e U) b f =
        fun a => (reply hit U b f a + pin hit e f a) + -(2 * pin hit e (reply hit U b f) a) := by
      funext a
      simp only [reply,pin,odd_insert hit he]
      cases hit e a <;> cases oddOn hit U a <;> cases b <;> simp <;> ring
    rw [eqn]
    exact good_add B hit (good_add B hit ih (good_pin B hit hf e))
      (good_neg B hit (good_double_pin B hit ih e))


def answers (qs : List (Finset E × Bool)) (f : A → ℤ) (a : A) : ℤ :=
  if ∀ q ∈ qs, oddOn hit q.1 a = q.2 then f a else 0

theorem good_answers {m : ℤ} (qs : List (Finset E × Bool)) {d : ℕ} {f : A → ℤ}
    (hf : Good B hit m (d + qs.length) f) : Good B hit m d (answers hit qs f) := by
  induction qs generalizing f with
  | nil =>
    have he : answers hit [] f = f := by funext a; simp [answers]
    simpa [he] using hf
  | cons q qs ih =>
    have hq : Good B hit m (d + qs.length) (reply hit q.1 q.2 f) :=
      good_reply B hit (by simpa [Nat.add_assoc] using hf) q.1 q.2
    have he : answers hit (q :: qs) f = answers hit qs (reply hit q.1 q.2 f) := by
      funext a
      simp only [answers,reply,List.forall_mem_cons]
      split_ifs <;> simp_all
    rw [he]
    exact ih hq

theorem transcript_dvd {m d f} (hf : Good B hit m d f)
    (M : Fin d → Finset E) (b : Fin d → Bool) (Z : Finset E) :
    m ∣ ∑ a ∈ B.filter (fun a => ∀ i, oddOn hit (M i) a = b i), signed hit Z f a := by
  let qs := List.ofFn (fun i => (M i, b i))
  have hz : Good B hit m (0 + qs.length) (signed hit Z f) := by
    simpa [qs] using good_sign B hit hf Z
  have hd := good_answers B hit qs hz (∅ : Finset E)
  simpa [total,answers,qs,Finset.sum_filter,List.mem_ofFn] using hd


theorem small_pins (P : Finset E) {d : ℕ} (hP : P.card ≤ d) :
    ∃ (M : Fin d → Finset E) (b : Fin d → Bool), ∀ a : A,
      (∀ i, oddOn hit (M i) a = b i) ↔ ∀ e ∈ P, hit e a = true := by
  classical
  let enum : ↥P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  let M (i : Fin d) : Finset E :=
    if h : i.val < P.card then {(enum.symm ⟨i.val,h⟩).val} else ∅
  let b (i : Fin d) : Bool := decide (i.val < P.card)
  refine ⟨M,b,?_⟩
  intro a
  have single (e : E) : oddOn hit {e} a = hit e a := by
    cases h : hit e a <;> simp [oddOn,Finset.filter_singleton,h]
  constructor
  · intro h e he
    let j := enum ⟨e,he⟩
    let i : Fin d := ⟨j.val,lt_of_lt_of_le j.isLt hP⟩
    have hi : i.val < P.card := j.isLt
    have heq : (⟨i.val,hi⟩ : Fin P.card) = j := rfl
    have hread := h i
    simpa [M,b,hi,single,heq,j] using hread
  · intro h i
    by_cases hi : i.val < P.card
    · simpa [M,b,hi,single] using h _ (enum.symm ⟨i.val,hi⟩).property
    · simp [M,b,hi,oddOn]

def toggleOne (e : E) (Z : Finset E) := if e ∈ Z then Z.erase e else insert e Z

theorem sign_toggle (e : E) (Z : Finset E) (f : A → ℤ) (a : A) :
    signed hit (toggleOne e Z) f a =
      (if hit e a then -signed hit Z f a else signed hit Z f a) := by
  classical
  have step (T : Finset E) (he : e ∉ T) :
      signed hit (insert e T) f a = (if hit e a then -signed hit T f a else signed hit T f a) := by
    simp only [signed,odd_insert hit he]
    cases hit e a <;> cases oddOn hit T a <;> simp
  by_cases he : e ∈ Z
  · rw [toggleOne,if_pos he]
    have h := step (Z.erase e) (Finset.notMem_erase e Z)
    rw [Finset.insert_erase he] at h
    cases hh : hit e a <;> simp_all
  · rw [toggleOne,if_neg he]
    exact step Z he

theorem pinned_recurrence (P : Finset E) (e : E) (Z : Finset E) (f : A → ℤ) :
    2 * total B hit (insert e P) (signed hit Z f) =
      total B hit P (signed hit Z f) - total B hit P (signed hit (toggleOne e Z) f) := by
  have heq : (fun a => 2 * pin hit e (signed hit Z f) a) =
      fun a => signed hit Z f a + -signed hit (toggleOne e Z) f a := by
    funext a
    rw [sign_toggle]
    cases h : hit e a <;> simp [pin,h] <;> ring
  rw [← total_pin,← total_double,heq,total_add,total_neg,sub_eq_add_neg]

theorem transcript_good {m : ℤ} {d : ℕ} {f : A → ℤ}
    (h : ∀ (M : Fin d → Finset E) (b : Fin d → Bool) (Z : Finset E),
      m ∣ ∑ a ∈ B.filter (fun a => ∀ i, oddOn hit (M i) a = b i), signed hit Z f a) :
    Good B hit m d f := by
  have allpins (P : Finset E) : ∀ Z : Finset E,
      m ∣ (2:ℤ) ^ (P.card-d) * total B hit P (signed hit Z f) := by
    induction P using Finset.strongInductionOn with
    | _ P ih =>
      intro Z
      by_cases hle : P.card ≤ d
      · obtain ⟨M,b,hm⟩ := small_pins hit P hle
        simpa [total,Finset.sum_filter,hm,Nat.sub_eq_zero_of_le hle] using h M b Z
      · obtain ⟨e,he⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        let Q := P.erase e
        have hcard : Q.card = P.card - 1 := Finset.card_erase_of_mem he
        have hlt : Q ⊂ P := Finset.erase_ssubset he
        have reinsert : insert e Q = P := Finset.insert_erase he
        have hexp : P.card - d = (Q.card - d) + 1 := by omega
        rw [hexp,pow_succ,mul_assoc,← reinsert,pinned_recurrence,mul_sub]
        exact dvd_sub (ih Q hlt Z) (ih Q hlt (toggleOne e Z))
  intro P
  have h0 : signed hit (∅ : Finset E) f = f := by funext a; simp [signed,oddOn]
  simpa [h0] using allpins P ∅

end PEqualNP.Outside.L_pcx_604

open PEqualNP.Outside.L_pcx_604

theorem PEqualNP.Outside.L_pcx_604 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n d : ℕ) (m : ℤ),
  let E := Fin n × Fin n
  let S := Equiv.Perm (Fin n)
  ∀ H : Finset E,
    let boards := (Finset.univ : Finset S).filter (fun π => ∀ i, (i, π i) ∈ H)
    let read := fun (M : Finset E) (π : S) =>
      decide (((M.filter (fun e => π e.1 = e.2)).card % 2) = 1)
    (∀ (M : Fin d → Finset E) (b : Fin d → Bool) (Z : Finset E),
      m ∣ ∑ π ∈ boards.filter (fun π => ∀ i, read (M i) π = b i),
        (if read Z π then -(Equiv.Perm.sign π : ℤ) else (Equiv.Perm.sign π : ℤ))) ↔
    ∀ P : Finset E, P ⊆ H →
      (∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 ∨ e.2 = f.2 → e = f) →
      m ∣ (2 : ℤ) ^ (P.card - d) *
        (∑ π ∈ boards.filter (fun π => ∀ e ∈ P, π e.1 = e.2), (Equiv.Perm.sign π : ℤ)) := by
  classical
  dsimp only
  intro n d m H
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let hit (e : Fin n × Fin n) (π : Equiv.Perm (Fin n)) := decide (π e.1 = e.2)
  let B := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ i, (i, π i) ∈ H)
  let w (π : Equiv.Perm (Fin n)) := (Equiv.Perm.sign π : ℤ)
  have read_eq (Z : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
      oddOn hit Z π = decide (((Z.filter (fun e => π e.1 = e.2)).card % 2) = 1) := by
    simp [oddOn,hit]
  have ts (P : Finset (Fin n × Fin n)) :
      total B hit P w = ∑ π ∈ B.filter (fun π => ∀ e ∈ P, π e.1 = e.2), w π := by
    simp [total,Finset.sum_filter,hit]
  constructor
  · intro h
    have hg : Good B hit m d w := by
      apply transcript_good
      intro M b Z
      simpa only [B,signed,read_eq,w] using h M b Z
    intro P _ _
    simpa only [ts,B,w] using hg P
  · intro h M b Z
    have hg : Good B hit m d w := by
      intro P
      rw [ts]
      by_cases hw : ∃ π ∈ B, ∀ e ∈ P, π e.1 = e.2
      · obtain ⟨π,hπ,hp⟩ := hw
        have hs := (Finset.mem_filter.mp hπ).2
        apply h P
        · intro e he
          have hin := hs e.1
          simpa only [hp e he,Prod.eta] using hin
        · intro e he f hf hh
          rcases hh with hr | hc
          · exact Prod.ext hr (by rw [← hp e he,← hp f hf,hr])
          · exact Prod.ext (π.injective (by rw [hp e he,hp f hf,hc])) hc
      · have he : B.filter (fun π => ∀ e ∈ P, π e.1 = e.2) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro π hπ
          exact hw ⟨π,(Finset.mem_filter.mp hπ).1,(Finset.mem_filter.mp hπ).2⟩
        rw [he]
        simp
    simpa only [B,signed,read_eq,w] using transcript_dvd B hit hg M b Z

