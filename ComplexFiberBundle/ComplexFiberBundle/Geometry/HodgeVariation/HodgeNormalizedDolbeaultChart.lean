import ComplexFiberBundle.Geometry.HodgeVariation.OriginalHiggsRestriction
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveHodgePatch
import ComplexFiberBundle.Geometry.HodgeVariation.ProjectiveCurveReading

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

/-- The fixed-curve comparison on each marked surface is read on
the underlying surface. Only its restriction to a single complex
structure at a time is tested for smoothness. Neither a choice of
character coordinates nor a normalization occurs in this input. -/
def MarkedFixed (R : RadialCoordinates A genus L s) (ss : SemisimpleGroup G)
    {κ : Type*} (c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Subgroup G) (σ : Cartan L K) : Prop :=
  let _ := R.top
  let J := R.bundleAtlas ss
  ∀ δ : bundleLabels A genus L s ss,
    ∃ h : Marked.SmoothPart (ℂ × Coord d) (J δ) c (hodgeGroup L) 1 →
          FiberSpace L (curveCoordinates A) s,
      (∀ z y, h z = y ↔ reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K
        (LieCharts.ofComplex e L) z.2.val.val (flatValue y)) ∧
      ∀ (C : GeometricChart (Marked.smoothPlots (ℂ × Coord d) (J δ) c (hodgeGroup L) 1 R.T))
        (x : C.D.Pts), ∃ (B : QuotientChart L (curveCoordinates A)) (y : B.D.Pts),
          chartPoint B y = (h (C.c x)).val ∧
          Isomonodromy.FiberTrace (fun a => a.1) C x (fun a => (h a).val) B.D (chartPoint B) y

theorem marked_read (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (z : Marked.Total (R.bundleAtlas ss) c (hodgeGroup L) 1) :
    reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
      z.2.2.val.val (flatValue (character (R.bundleAtlas ss) c (hodgeGroup L) 1
        (R.normalized ss c χ (hc.atCenter ss Hₛ)) z)) := by
  let y := character (R.bundleAtlas ss) c (hodgeGroup L) 1
    (R.normalized ss c χ (hc.atCenter ss Hₛ)) z
  let x := Hₛ.symm y
  have hy : y = Hₛ x := (Hₛ.apply_symm_apply _).symm
  let a := centralCharacter R.N (R.bundleAtlas ss) c (hodgeGroup L) 1 R.φ R.α
    (hc.atCenter ss Hₛ)
  let i : (Σ δ, Y δ) ≃ Marked.AtBase (R.bundleAtlas ss) c (hodgeGroup L) 1
      (R.φ ⟨s,R.N.mem⟩) :=
    Equiv.sigmaCongrRight (fun δ => (χ δ (R.φ ⟨s,R.N.mem⟩)).symm)
  have he : (⟨z.1,χ z.1 z.2.1 z.2.2⟩ : Σ δ, Y δ) =
      ⟨(hc.markedPoint ss x.val).1,χ _ _ (hc.markedPoint ss x.val).2.2⟩ :=
    (i.trans a).injective (hy.trans (hc.normalized_origin ss χ Hₛ x).symm)
  have hx := hc.read_origin ss Hₛ K σ hh x
  rw [← hy] at hx
  generalize hc.markedPoint ss x.val = b at he hx
  rcases z with ⟨δ,u,p⟩
  rcases b with ⟨ε,v,q⟩
  have eq : δ = ε := (Sigma.mk.inj he).1
  subst ε
  exact (ht δ u p v q (eq_of_heq (Sigma.mk.inj he).2) _).mpr hx

theorem vertical (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (hf : MarkedFixed R ss c K σ) :
    let _ := R.top
    VerticalReadout (R.bundleAtlas ss) c (hodgeGroup L) 1 R.T
      (R.normalized ss c χ (hc.atCenter ss Hₛ)) := by
  intro top δ C x
  obtain ⟨h,hr,hd⟩ := hf δ
  have he (z : Marked.SmoothPart (ℂ × Coord d) (R.bundleAtlas ss δ) c (hodgeGroup L) 1) :
      character (R.bundleAtlas ss) c (hodgeGroup L) 1
        (R.normalized ss c χ (hc.atCenter ss Hₛ)) ⟨δ,z⟩ = h z :=
    ((hr _ _).mpr (hc.marked_read ss χ Hₛ K σ hh ht ⟨δ,z⟩)).symm
  have eq := funext (fun z => (he z).symm)
  rw [eq] at hd
  exact hd C x

end RadialCoordinates.Compatible

open RadialCoordinates.Compatible

/-- On the indicated smooth loci of a smooth projective family, the
original relative Higgs quotient over a neighborhood of s is a
topological product with the central smooth de Rham fiber. Its
central map is the prescribed Hodge correspondence. The product
also identifies the flat class and realizes the same map on every
ambient quotient restricting to the indicated local presentation. -/
theorem hodgeNormalizedDolbeaultChart (ss : SemisimpleGroup G)
    (K : Subgroup G) (σ : Cartan L K) :
    let D := projectivePatch A genus L s
    let R := D.R
    let _ := R.top
    let c := D.c
    let hc : R.Compatible c := D.legal
    ∀ {Y : bundleLabels A genus L s ss → Type*}
      (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
        Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
      (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s),
    AtOrigin ss Hₛ K σ →
    CharacterTest (R := R) (c := c) ss χ K σ →
    FixedHodge R ss K σ →
    BranchFoliations (R.bundleAtlas ss) c (hodgeGroup L) 1 R.T χ →
    MarkedFixed R ss c K σ →
    HolomorphicSections A (R.actualPlots ss) (R.projection ss) →
    (∀ z, ∃ C : GeometricChart (R.actualPlots ss), z ∈ range C.c) →
    let _ := familyTopology (R.actualPlots ss)
    IsOpen R.N.domain ∧ s ∈ R.N.domain ∧
    (∀ t : ↥R.N.domain, ∀ B : Model.{u,w,l}
      (markedSurface (R.α t).symm (centralSurface A genus s)) (hodgeGroup L),
      ∃! δ : bundleLabels A genus L s ss, SmoothIsom B.A (R.localAtlas ss δ t)) ∧
    (let F := fun δ : bundleLabels A genus L s ss => (rep δ).A
     inducedPlots (Saturated (across (ℂ × Coord d) F c (hodgeGroup L) 1 R.T))
       (regularInclusion (ℂ × Coord d) F c (hodgeGroup L) 1) =
       Marked.totalPlots (R.bundleAtlas ss) c (hodgeGroup L) 1 R.T) ∧
    ∃ P : R.actual ss ≃ₜ (↥R.N.domain × FiberSpace L (curveCoordinates A) s),
      (∀ z, (P z).1.val = R.projection ss z) ∧
      (∀ x : R.actualCenter ss, P x.val = (⟨s,R.N.mem⟩,Hₛ x)) ∧
      R.OnPreimage ss P ∧
      (∀ z, P z = (flatProduct R.N L).τ (hc.originalMap ss χ Hₛ z)) ∧
      (∀ z : R.actual ss, ∀ y : FiberSpace L (curveCoordinates A) z.2.1.val,
        y.val = (hc.originalMap ss χ Hₛ z).val ↔
          flatValue y = pullClass (LieCharts.ofComplex e L) (R.α z.2.1).symm (flatValue (P z).2)) ∧
      (∀ z : R.actual ss,
        reads (H := hodgeGroup L) (k := (1:G)) σ.adjoint K (LieCharts.ofComplex e L)
          z.2.2.val.val (flatValue (hc.originalFixed ss χ Hₛ z.2.1 ⟨z,rfl⟩))) ∧
      SmoothInCharts (hc.originalMap ss χ Hₛ) (R.actualPlots ss) := by
  intro D R top c hc Y χ Hₛ hh ht hf hp hv hs hd
  let _ := familyTopology (R.actualPlots ss)
  have hr := hc.fixed_regularity ss χ Hₛ K σ hh ht hf
  have hv' := hc.vertical ss χ Hₛ K σ hh ht hv
  obtain ⟨P,hp',hc',he,hf',hg⟩ := hc.projective_product ss χ Hₛ hp hv' hs hr hd
  exact ⟨R.N.isOpen,R.N.mem,R.exhaustive ss,hc.components ss,P,hp',hc',
    R.on_preimage ss P hp',he,hf',hc.original_read ss χ Hₛ K σ hh ht,hg⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end