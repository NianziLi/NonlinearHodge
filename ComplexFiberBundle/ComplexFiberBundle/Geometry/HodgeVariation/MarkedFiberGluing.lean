import ComplexFiberBundle.Geometry.HodgeVariation.MarkedJointAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDiskRestriction

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
open DeRhamCharts Marked JointReal Unramified

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace Gluing

variable {B U Z : Type*} {Q : U → Type*} {Φ : U → B} {π : Z → B}

/-- On each fiber, the original stable classes in the chart selected at
that point. No quotient of this set by a target equivalence is taken. -/
abbrev Points (p : ∀ i, Q i → U) := Σ t : U, {x : Q t // p t x = t}

variable (p : ∀ i, Q i → U) (m : ∀ i, Q i → Z)

def value (x : Points p) : Z := m x.1 x.2.val

def tests (r : ∀ i, Plots (Q i)) (k : ∀ i, Q i → Points p) : Plots (Points p) :=
  fun D q => ∃ i, ∃ a : D.Pts → Q i, r i D a ∧ ∀ t, q t = k i (a t)

/-- Pointwise identification of a class written in two different
markings. It is the inverse curve pullback in the second marking
applied to the point in the first. -/
def Matches (k : ∀ i, Q i → Points p) : Prop :=
  ∀ i x, (k i x).1 = p i x ∧ value p m (k i x) = m i x

def Glued (Φ : U → B) (π : Z → B) (r : ∀ i, Plots (Q i)) (s : Plots Z) : Prop :=
  (∀ x, π (value p m x) = Φ x.1) ∧
  (∀ t z, π z = Φ t → ∃! x : Points p, x.1 = t ∧ value p m x = z) ∧
  ∃! k : ∀ i, Q i → Points p, Matches p m k ∧
    (∀ i, Function.Injective (k i)) ∧
    (∀ i x, ∀ h : p i x = i, k i x = ⟨i,x,h⟩) ∧
    (∀ i j x y, k i x = k j y ↔ p i x = p j y ∧ m i x = m j y) ∧
    QuotientHol (tests p r k) s (value p m)

theorem glue (r : ∀ i, Plots (Q i)) (s : Plots Z)
    (hov : ∀ i x, π (m i x) = Φ (p i x))
    (inj : ∀ i x y, p i x = p i y → m i x = m i y → x = y)
    (onto : ∀ t z, π z = Φ t → ∃ x, p t x = t ∧ m t x = z)
    (maps : ∀ i D q, r i D q → s D (fun t => m i (q t))) :
    Glued p m Φ π r s := by
  have hu (x y : Points p) (h : x.1 = y.1) (e : value p m x = value p m y) : x = y := by
    rcases x with ⟨b,x,hx⟩
    rcases y with ⟨c,y,hy⟩
    change b = c at h
    subst c
    cases inj b x y (hx.trans hy.symm) e
    rfl
  have lift' (t : U) (z : Z) (h : π z = Φ t) :
      ∃! x : Points p, x.1 = t ∧ value p m x = z := by
    obtain ⟨x,hx,he⟩ := onto t z h
    exact ⟨⟨t,x,hx⟩,⟨rfl,he⟩,fun y hy => hu _ _ hy.1 (hy.2.trans he.symm)⟩

  have ex (i : U) (x : Q i) := (lift' _ _ (hov i x)).exists
  choose k hk using ex
  refine ⟨?_,lift',k,⟨hk,?_,?_,?_,?_⟩,?_⟩
  · rintro ⟨i,x,hx⟩
    exact (hov i x).trans (congrArg Φ hx)
  · intro i x y e
    exact inj i x y (by rw [← (hk i x).1,← (hk i y).1,e])
      (by rw [← (hk i x).2,← (hk i y).2,e])
  · exact fun i x hx => hu _ _ ((hk i x).1.trans hx) (hk i x).2
  · intro i j x y
    rw [← (hk i x).1,← (hk j y).1,← (hk i x).2,← (hk j y).2]
    exact ⟨fun e => e ▸ ⟨rfl,rfl⟩,fun h => hu _ _ h.1 h.2⟩
  · apply quotientHol_of_families
    rintro D q ⟨i,a,ha,hq⟩
    have e : (fun t => value p m (q t)) = fun t => m i (a t) := by
      funext t
      rw [hq t,(hk i (a t)).2]
    rw [e]
    exact maps i D a ha
  · intro j hj
    funext i x
    exact hu _ _ ((hj.1 i x).1.trans (hk i x).1.symm)
      ((hj.1 i x).2.trans (hk i x).2.symm)


def kind {K : Type*} (d : ∀ j, Q j → K) (x : Points p) := d x.1 x.2.val

variable {K : Type*} (d : ∀ j, Q j → K) (l : Z → K)

def Branches (Φ : U → B) (π : Z → B) (r : ∀ i, Plots (Q i)) (s : Plots Z)
    (d : ∀ j, Q j → K) (l : Z → K) : Prop :=
  ∃ (e : ∀ x, l (value p m x) = kind p d x) (k : ∀ j, Q j → Points p),
    Matches p m k ∧
    (∀ j y, kind p d (k j y) = d j y) ∧
    ∀ δ, let f : {x // kind p d x = δ} → {z // l z = δ} :=
      fun x => ⟨value p m x.val,(e x.val).trans x.property⟩
    QuotientHol (inducedPlots (tests p r k) Subtype.val) (inducedPlots s Subtype.val) f ∧
    (∀ x, π (f x).val = Φ x.val.1) ∧
    ∀ t (z : {z // l z = δ}), π z.val = Φ t → ∃! x : {x // kind p d x = δ}, x.val.1 = t ∧ f x = z

theorem branches (r : ∀ i, Plots (Q i)) (s : Plots Z)
    (ht : ∀ i x, l (m i x) = d i x)
    (maps : ∀ i D q, r i D q → s D (fun t => m i (q t)))
    (hg : Glued p m Φ π r s) : Branches p m Φ π r s d l := by
  obtain ⟨hp,hs,k,⟨hk,_⟩,_⟩ := hg
  have e (x : Points p) : l (value p m x) = kind p d x := ht x.1 x.2.val
  refine ⟨e,k,hk,fun j y => ?_,?_⟩
  · rw [← e,(hk j y).2,ht]
  intro δ f
  refine ⟨?_,fun x => hp x.val,?_⟩
  · apply quotientHol_of_families
    rintro D q ⟨i,a,ha,hq⟩
    change s D (fun t => value p m (q t).val)
    have h : (fun t => value p m (q t).val) = fun t => m i (a t) :=
      funext fun t => (congrArg (value p m) (hq t)).trans (hk i _).2
    rw [h]
    exact maps i D a ha
  · intro t z hz
    obtain ⟨x,⟨h,hz'⟩,hu⟩ := hs t z.val hz
    have hx : kind p d x = δ := (e x).symm.trans ((congrArg l hz').trans z.property)
    refine ⟨⟨x,hx⟩,⟨h,Subtype.ext hz'⟩,fun y hy => Subtype.ext ?_⟩
    exact hu y.val ⟨hy.1,congrArg Subtype.val hy.2⟩

end Gluing

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes.AllModels
end
