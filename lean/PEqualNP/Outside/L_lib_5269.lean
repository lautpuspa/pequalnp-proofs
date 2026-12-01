import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5269

variable {G A B : Type} [AddCommGroup G]

def orb (f : G → A → A) (g : G → B → B) (a : A) (b : B) : Set (A × B) :=
  {z | ∃ t : G, z = (f t a, g (-t) b)}

def sh (f : G → A → A) (s : G) (u : Set (A × B)) : Set (A × B) :=
  (fun z : A × B => (f s z.1, z.2)) '' u

def Law (f : G → A → A) := ∀ (s t : G) (a : A), f (s+t) a = f s (f t a)
def ZeroLaw (f : G → A → A) := ∀ a, f 0 a = a

theorem actions_comm {f : G → A → A} (hf : Law f) (s t : G) (a : A) :
    f s (f t a) = f t (f s a) := by rw [← hf, add_comm s t, hf]

theorem sh_comp {f : G → A → A} (hf : Law f) :
    Law (sh (B := B) f) := by
  intro s t u
  ext z
  constructor
  · rintro ⟨⟨a,b⟩,hu,rfl⟩
    exact ⟨(f t a,b),⟨(a,b),hu,rfl⟩,Prod.ext (hf s t a).symm rfl⟩
  · rintro ⟨_,⟨⟨a,b⟩,hu,rfl⟩,rfl⟩
    exact ⟨(a,b),hu,Prod.ext (hf s t a) rfl⟩

theorem sh_zero {f : G → A → A} (hf : ZeroLaw f) :
    ZeroLaw (sh (B := B) f) := by
  intro u
  ext z
  constructor
  · rintro ⟨⟨a,b⟩,hu,rfl⟩
    simpa only [hf a] using hu
  · intro hz
    exact ⟨z,hz,Prod.ext (hf _) rfl⟩

theorem sh_inj {f : G → A → A} (hf : Law f) (h0 : ZeroLaw f) (s : G)
    {u v : Set (A × B)} : sh f s u = sh f s v ↔ u = v := by
  constructor
  · intro h
    have hh := congrArg (sh f (-s)) h
    simpa only [← sh_comp hf (-s) s _,neg_add_cancel,sh_zero h0 _] using hh
  · rintro rfl
    rfl

theorem sh_orb {f : G → A → A} (g : G → B → B) (hf : Law f) (s : G) (a : A) (b : B) :
    sh f s (orb f g a b) = orb f g (f s a) b := by
  ext z
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t,Prod.ext (actions_comm hf s t a) rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(f t a,g (-t) b),⟨t,rfl⟩,Prod.ext (actions_comm hf s t a) rfl⟩

theorem orb_at {f : G → A → A} {g : G → B → B} (hf : Law f) (hg : Law g)
    (a : A) (b : B) (t : G) : orb f g (f t a) (g (-t) b) = orb f g a b := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨s+t,?_⟩
    have hg' : g (-s) (g (-t) b) = g (-(s+t)) b := calc
      g (-s) (g (-t) b) = g (-s + -t) b := (hg _ _ _).symm
      _ = g (-(s+t)) b := congrArg (fun u => g u b) (by abel)
    exact Prod.ext (hf s t a).symm hg'
  · rintro ⟨s,rfl⟩
    refine ⟨s-t,Prod.ext ?_ ?_⟩
    · rw [← hf]; simp
    · have hh : -(s-t) + -t = -s := by abel
      rw [← hg,hh]

variable {L X R : Type} (fl : G → L → L) (fx : G → X → X) (fr : G → R → R)

def pre (l : L) (x : X) := orb fl (fun t y => fx (-t) y) l x
def suf (u : Set (L × X)) (r : R) := orb (sh fl) fr u r
def transport (w : Set (Set (L × X) × R)) (a : X) (v : Set (L × R)) :=
  ∃ u l r, (u,r) ∈ w ∧ (l,a) ∈ u ∧ (l,r) ∈ v

theorem pre_at (hx : ∀ x y, ∃! t, fx t x = y) (l : L) (x : X) (d : G) (b : L) :
    (b,fx d x) ∈ pre fl fx l x ↔ b = fl d l := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    simp only [neg_neg] at h2
    have ht : t = d := (hx x (fx d x)).unique h2.symm rfl
    simpa [ht] using h1
  · rintro rfl
    exact ⟨d,by simp⟩

theorem transport_at (hl : Law fl) (h0 : ZeroLaw fl) (hr : Law fr) (r0 : ZeroLaw fr)
    (hx : ∀ x y, ∃! t, fx t x = y) (l : L) (x : X) (r : R) (d : G)
    (v : Set (L × R)) (hv : ∃ a b, v = orb fl fr a b) :
    transport (suf fl fr (pre fl fx l x) r) (fx d x) v ↔ v = orb fl fr (fl d l) r := by
  constructor
  · rintro ⟨u,y,b,⟨t,ht⟩,hy,hm⟩
    obtain ⟨hu,hb⟩ := Prod.mk.inj ht
    subst u
    subst b
    rw [show sh fl t (pre fl fx l x) = pre fl fx (fl t l) x from sh_orb _ hl _ _ _] at hy
    have yy := (pre_at fl fx hx (fl t l) x d y).mp hy
    rw [yy,actions_comm hl d t] at hm
    obtain ⟨a,b,rfl⟩ := hv
    obtain ⟨k,hk⟩ := hm
    have hh := congrArg (fun z : L × R => orb fl fr z.1 z.2) hk
    simpa only [orb_at hl hr] using hh.symm
  · rintro rfl
    refine ⟨pre fl fx l x,fl d l,r,⟨0,?_⟩,(pre_at fl fx hx l x d _).mpr rfl,⟨0,?_⟩⟩
    · simp only [neg_zero,sh_zero h0 _,r0 _]
    · simp only [neg_zero,h0 _,r0 _]

end PEqualNP.Outside.L_lib_5269

open PEqualNP.Outside.L_lib_5269 in
theorem PEqualNP.Outside.L_lib_5269 : ∀ (p : ℕ), 2 ≤ p →
  ∀ (L X R : Type), Finite L → Finite X → Finite R →
    ∀ (actL : ZMod p → L → L) (actX : ZMod p → X → X) (actR : ZMod p → R → R),
      let isTorsor {A : Type} (act : ZMod p → A → A) : Prop :=
        Nonempty A ∧
        (∀ x, act 0 x = x) ∧
        (∀ (s t : ZMod p) x, act (s + t) x = act s (act t x)) ∧
        (∀ x y, ∃! t : ZMod p, act t x = y)
      let orbit {A B : Type} (actA : ZMod p → A → A) (actB : ZMod p → B → B)
          (a : A) (b : B) : Set (A × B) :=
        {z | ∃ t : ZMod p, z = (actA t a, actB (-t) b)}
      let shiftLeft {A B : Type} (actA : ZMod p → A → A) (s : ZMod p)
          (u : Set (A × B)) : Set (A × B) :=
        Set.image (fun z : A × B => (actA s z.1, z.2)) u
      let prefixOrbit (l : L) (x : X) : Set (L × X) :=
        orbit actL (fun t y => actX (-t) y) l x
      let suffixOrbit (u : Set (L × X)) (r : R) : Set (Set (L × X) × R) :=
        orbit (shiftLeft actL) actR u r
      let resultOrbit (l : L) (r : R) : Set (L × R) :=
        orbit actL actR l r
      let isPrefixOrbit (u : Set (L × X)) : Prop := ∃ l x, u = prefixOrbit l x
      let isSuffixOrbit (w : Set (Set (L × X) × R)) : Prop :=
        ∃ u r, isPrefixOrbit u ∧ w = suffixOrbit u r
      let isResultOrbit (v : Set (L × R)) : Prop := ∃ l r, v = resultOrbit l r
      let cancelsTo (u : Set (L × X)) (a : X) (l : L) : Prop := (l, a) ∈ u
      let transportsTo (w : Set (Set (L × X) × R)) (a : X) (v : Set (L × R)) : Prop :=
        ∃ u l r, (u, r) ∈ w ∧ cancelsTo u a l ∧ (l, r) ∈ v
      isTorsor actL → isTorsor actX → isTorsor actR →
        (∀ u, isPrefixOrbit u → ∀ a, ∃! l, cancelsTo u a l) ∧
        (∀ l x (d : ZMod p), cancelsTo (prefixOrbit l x) (actX d x) (actL d l)) ∧
        (∀ w, isSuffixOrbit w → ∀ a, ∃! v, isResultOrbit v ∧ transportsTo w a v) ∧
        (∀ l x r (d : ZMod p),
          transportsTo (suffixOrbit (prefixOrbit l x) r) (actX d x) (resultOrbit (actL d l) r)) ∧
        (∀ w v a (s : ZMod p), isSuffixOrbit w → isResultOrbit v →
          let shiftedV := shiftLeft actL s v
          let shiftedW := shiftLeft (shiftLeft actL) s w
          isResultOrbit shiftedV ∧ isSuffixOrbit shiftedW ∧
            (transportsTo w (actX s a) shiftedV ↔ transportsTo w a v) ∧
            (transportsTo shiftedW a shiftedV ↔ transportsTo w a v)) := by
  intro p _ L X R _ _ _ fl fx fr
  dsimp only
  intro tl tx tr
  obtain ⟨_,l0,hl,_⟩ := tl
  obtain ⟨_,_,hxa,hxu⟩ := tx
  obtain ⟨_,r0,hr,_⟩ := tr
  let valid (v : Set (L × R)) := ∃ l r, v = orb fl fr l r
  have norm := transport_at fl fx fr hl l0 hr r0 hxu
  change (∀ u, (∃ l x, u = pre fl fx l x) → ∀ a, ∃! l, (l,a) ∈ u) ∧
    (∀ l x d, (fl d l,fx d x) ∈ pre fl fx l x) ∧
    (∀ w, (∃ u r, (∃ l x, u = pre fl fx l x) ∧ w = suf fl fr u r) → ∀ a,
      ∃! v, valid v ∧ transport w a v) ∧
    (∀ l x r d, transport (suf fl fr (pre fl fx l x) r) (fx d x) (orb fl fr (fl d l) r)) ∧
    (∀ w v a s, (∃ u r, (∃ l x, u = pre fl fx l x) ∧ w = suf fl fr u r) → valid v →
      valid (sh fl s v) ∧ (∃ u r, (∃ l x, u = pre fl fx l x) ∧ sh (sh fl) s w = suf fl fr u r) ∧
        (transport w (fx s a) (sh fl s v) ↔ transport w a v) ∧
        (transport (sh (sh fl) s w) a (sh fl s v) ↔ transport w a v))
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro _ ⟨l,x,rfl⟩ a
    obtain ⟨d,rfl,_⟩ := hxu x a
    exact ⟨fl d l,(pre_at fl fx hxu l x d _).mpr rfl,
      fun b hb => (pre_at fl fx hxu l x d b).mp hb⟩
  · intro l x d
    exact (pre_at fl fx hxu l x d _).mpr rfl
  · rintro _ ⟨_,r,⟨l,x,rfl⟩,rfl⟩ a
    obtain ⟨d,rfl,_⟩ := hxu x a
    have hv : valid (orb fl fr (fl d l) r) := ⟨_,_,rfl⟩
    refine ⟨_,⟨hv,(norm l x r d _ hv).mpr rfl⟩,?_⟩
    rintro v ⟨hvalid,hh⟩
    exact (norm l x r d v hvalid).mp hh
  · intro l x r d
    exact (norm l x r d _ ⟨_,_,rfl⟩).mpr rfl
  · rintro _ _ a s ⟨_,r,⟨l,x,rfl⟩,rfl⟩ ⟨b,c,rfl⟩
    obtain ⟨d,rfl,_⟩ := hxu x a
    have shiftW : sh (sh fl) s (suf fl fr (pre fl fx l x) r) = suf fl fr (pre fl fx (fl s l) x) r := by
      change sh (sh fl) s (orb (sh fl) fr (pre fl fx l x) r) = _
      rw [sh_orb fr (sh_comp hl)]
      change suf fl fr (sh fl s (orb fl (fun t y => fx (-t) y) l x)) r = _
      rw [sh_orb _ hl]
      rfl
    have hV : valid (sh fl s (orb fl fr b c)) := ⟨_,_,sh_orb fr hl s b c⟩
    have hV0 : valid (orb fl fr b c) := ⟨_,_,rfl⟩
    refine ⟨hV,⟨_,r,⟨fl s l,x,rfl⟩,shiftW⟩,?_,?_⟩
    · rw [← hxa s d x,norm l x r (s+d) _ hV,norm l x r d _ hV0,hl s d l,← sh_orb fr hl s (fl d l) r]
      exact sh_inj hl l0 s
    · rw [shiftW,norm (fl s l) x r d _ hV,norm l x r d _ hV0,actions_comm hl d s l,← sh_orb fr hl]
      exact sh_inj hl l0 s
