import ComplexFiberBundle.Geometry.HodgeVariation.CharacterIdentification
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCartan
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonReadGauge

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e) (s : S)


open SmoothModel Isom

namespace RadialCoordinates.Compatible

variable {A genus L s} {R : RadialCoordinates A genus L s}
    {κ : Type*} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)


variable (K : Subgroup G) (σ : Cartan L K)

/-- The prescribed correspondence at s reads the flat connection
of the original smooth Higgs classes in the projective curve charts. -/
def AtOrigin : Prop :=
  let t : ↥R.N.domain := ⟨s,R.N.mem⟩
  ∀ δ (x : Marked.GoodFiber (ℂ × Coord d) (R.localAtlas ss δ t)
      (R.originalCharts t) (hodgeGroup L) 1),
    reads (H := hodgeGroup L) (k := (1 : G)) σ.adjoint K (LieCharts.ofComplex e L)
      x.val.val (flatValue (Hₛ ⟨⟨δ,t,x⟩,rfl⟩))

/-- Only matching character values of one fixed smooth bundle type
are tested. No topology or normalization is imposed on Y. -/
def CharacterTest : Prop :=
  ∀ δ b x b' x', χ δ b x = χ δ b' x' →
    ∀ q, reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L) x.val.val q ↔
      reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L) x'.val.val q

abbrev markedPoint (z : R.actual ss) :=
  toJoint R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α (hc.toMarked ss z)

theorem read_pull (z : R.actual ss) (q : FlatClass (LieCharts.ofComplex e L) (CurveFiber f s)) :
    reads (H := hodgeGroup L) (k := (1 : G)) σ.adjoint K (LieCharts.ofComplex e L)
      z.2.2.val.val (pullClass (LieCharts.ofComplex e L) (R.α z.2.1).symm q) ↔
    reads (H := hodgeGroup L) (k := (1 : G)) σ.adjoint K (LieCharts.ofComplex e L)
      (hc.markedPoint ss z).2.2.val.val q := by
  have hs : Same z.2.2.val.val (hc.toMarked ss z).2.2.val.val := by
    let f₀ := (hc.change R).classes (ℂ × Coord d)
      (R.localAtlas ss z.1 z.2.1) (hodgeGroup L) 1
    change Same z.2.2.val.val (f₀ z.2.2.val.val)
    generalize z.2.2.val.val = x
    refine Quot.inductionOn x ?_
    intro u
    exact ⟨u,(hc.change R).pair _ _ _ _ u,rfl,rfl,gauge.refl u.property.1⟩
  exact (hs.reads_iff _).trans
    (read_marked_fiber (H := hodgeGroup L) (k := 1) (R.α z.2.1).symm (hc.toMarked ss z).2.2 q)

theorem read_origin (h : AtOrigin ss Hₛ K σ) (x : R.actualCenter ss) :
    reads (H := hodgeGroup L) (k := (1 : G)) σ.adjoint K (LieCharts.ofComplex e L)
      (hc.markedPoint ss x.val).2.2.val.val (flatValue (Hₛ x)) := by
  rcases x with ⟨⟨δ,t,x⟩,ht⟩
  have he : t = (⟨s,R.N.mem⟩ : ↥R.N.domain) := Subtype.ext ht
  subst t
  let z : R.actualCenter ss := ⟨⟨δ,⟨s,R.N.mem⟩,x⟩,rfl⟩
  have hp := (R.formula ⟨s,R.N.mem⟩ (Hₛ z) (Hₛ z)).mp
    (congrArg Prod.snd ((flatProduct R.N L).normal (Hₛ z)))
  apply (hc.read_pull ss K σ z.val (flatValue (Hₛ z))).mp
  exact hp ▸ h δ x

theorem equal_read (h : CharacterTest (R := R) (c := c) ss χ K σ) (z x : R.actual ss)
    (he : hc.rawCharacter ss χ z = hc.rawCharacter ss χ x)
    (q : FlatClass (LieCharts.ofComplex e L) (CurveFiber f s)) :
    reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      (hc.markedPoint ss z).2.2.val.val q ↔
    reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      (hc.markedPoint ss x).2.2.val.val q := by
  change (⟨(hc.markedPoint ss z).1, χ _ _ (hc.markedPoint ss z).2.2⟩ : Σ δ, Y δ) =
    ⟨(hc.markedPoint ss x).1, χ _ _ (hc.markedPoint ss x).2.2⟩ at he
  generalize hc.markedPoint ss z = a, hc.markedPoint ss x = b at *
  rcases a with ⟨δ,u,y⟩
  rcases b with ⟨ε,v,w⟩
  have eq : δ = ε := (Sigma.mk.inj he).1
  subst ε
  exact h δ u y v w (eq_of_heq (Sigma.mk.inj he).2) q

/-- In the original coordinates the comparison is the Hodge map.
It records the germ class of the connection read from the reduction. -/
theorem original_read (hh : AtOrigin ss Hₛ K σ) (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (z : R.actual ss) :
    reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      z.2.2.val.val (flatValue (hc.originalFixed ss χ Hₛ z.2.1 ⟨z,rfl⟩)) := by
  let y := hc.originalFixed ss χ Hₛ z.2.1 ⟨z,rfl⟩
  let x := Hₛ.symm (hc.normalizedValue ss χ Hₛ z)
  have hz : hc.normalizedValue ss χ Hₛ z = Hₛ x := (Hₛ.apply_symm_apply _).symm
  have he := hc.level ss χ Hₛ (hz.trans (hc.normalized_origin ss χ Hₛ x).symm)
  have hp : flatValue y = pullClass (LieCharts.ofComplex e L)
      (R.α z.2.1).symm (flatValue (hc.normalizedValue ss χ Hₛ z)) :=
    (R.comparison_iff ss c χ (hc.atCenter ss Hₛ) (hc.toMarked ss z) y).mp rfl
  change reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
    z.2.2.val.val (flatValue y)
  rw [hp,hz]
  exact (hc.read_pull ss K σ z _).mpr ((hc.equal_read ss χ K σ ht z x.val he _).mpr
    (hc.read_origin ss Hₛ K σ hh x))

/-- The fixed-curve Hodge theorem, expressed entirely on one fiber
at a time. The real derivatives are only taken in its two slices. -/
def FixedHodge (R : RadialCoordinates A genus L s) (ss : SemisimpleGroup G)
    (K : Subgroup G) (σ : Cartan L K) : Prop :=
  ∀ t : ↥R.N.domain, ∃ θ : {z : R.actual ss // R.projection ss z = t.val} ≃
      FiberSpace L (curveCoordinates A) t.val,
    (∀ δ (x : Marked.GoodFiber (ℂ × Coord d) (R.localAtlas ss δ t)
      (R.originalCharts t) (hodgeGroup L) 1) (y : FiberSpace L (curveCoordinates A) t.val),
      θ ⟨⟨δ,t,x⟩,rfl⟩ = y ↔
        reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
          x.val.val (flatValue y)) ∧
    FixedRegular (R.projection ss) (R.actualPlots ss) t.val θ

theorem fixed_regularity (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (hf : FixedHodge R ss K σ) (t : ↥R.N.domain) :
    FixedRegular (R.projection ss) (R.actualPlots ss) t.val (hc.originalFixed ss χ Hₛ t) := by
  obtain ⟨θ,hθ,hr⟩ := hf t
  have eq : θ = hc.originalFixed ss χ Hₛ t := by
    apply Equiv.ext
    rintro ⟨⟨δ,u,x⟩,hu⟩
    have he : u = t := Subtype.ext hu
    subst u
    exact (hθ δ x _).mpr (hc.original_read ss χ Hₛ K σ hh ht ⟨δ,t,x⟩)
  rw [← eq]
  exact hr

end RadialCoordinates.Compatible

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end