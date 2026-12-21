import NonlinearBKNMorphism.Geometry.HarmonicMetric.AssociatedPolarization
import NonlinearBKNMorphism.Geometry.Correspondence.HolomorphicSubmersion
import NonlinearBKNMorphism.Geometry.Subfibrations.ProductSmooth

/-!
# The degree formula directly from the principal quotient

The smooth real reduction gives genuine product trivializations. Use
the complex structure of the holomorphic quotient on the vertical
kernel, obtaining the complex bundle required by the degree theory.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E

open Graphs.Hamiltonian


local instance quotientBase : IsManifold 𝓘(ℝ,B) ∞ S.carrier := realBaseSmooth B S.carrier
local instance quotientDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier] [Nonempty Y]

omit [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
    [T2Space Y] [SecondCountableTopology Y] [FiniteDimensional ℝ E] in
include i in
theorem bundle_data : Function.Surjective Q.f ∧
    ∀ s : S.carrier, ∃ (U : Set S.carrier) (e : OpenPartialHomeomorph X (S.carrier × Y)),
      s ∈ U ∧ SmoothTrivialization («B» := S.model) (V := E) Q.f U e := by
  have hs : Function.Surjective Q.f := by
    intro s
    obtain ⟨_,r,_,_,hu,hr,_⟩ := i.bundle.frames s
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact ⟨Q.q (i.inc (r s),y),(Q.over _ _).trans ((i.over _).trans (hr _ hu).1)⟩
  refine ⟨hs,?_⟩
  intro s
  obtain ⟨x,hx⟩ := hs s
  obtain ⟨c,hc⟩ := fiberChart_exists Q i x
  let f := fun z => (Q.f z,c.coord z)
  let q := fun t : S.carrier × Y => Q.q (i.inc (c.sectionMap t.1),t.2)
  have hf : ContMDiffOn 𝓘(ℝ,A) ((𝓘(ℝ,B)).prod (𝓘(ℝ,E))) ∞ f (Q.f ⁻¹' c.U) := by
    intro z hz
    exact (((smooth_of_complex (holomorphic_smooth Q.holF)) z).prodMk
      (c.smooth z hz)).contMDiffWithinAt
  have hq : ContMDiffOn ((𝓘(ℝ,B)).prod (𝓘(ℝ,E))) 𝓘(ℝ,A) ∞ q (c.U ×ˢ Set.univ) := by
    intro z hz
    have hd : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,E))) 𝓘(ℝ,B) ∞ Prod.fst z := contMDiff_fst _
    have he : ContMDiffAt ((𝓘(ℝ,B)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞ Prod.snd z := contMDiff_snd _
    have h := (i.smooth _).comp z ((c.section_smooth _ hz.1).comp z hd)
    exact ((Q.smoothQ _).comp z (h.prodMk he)).contMDiffWithinAt
  have hp (t : S.carrier) (ht : t ∈ c.U) : π.proj (i.inc (c.sectionMap t)) = t := by
    obtain ⟨z,rfl⟩ := hs t
    exact (Q.over _ (c.coord z)).symm.trans (congrArg Q.f (c.inverse _ ht))
  have he (z : S.carrier × Y) (hz : z ∈ c.U ×ˢ Set.univ) : Q.f (q z) = z.1 :=
    (Q.over _ _).trans (hp z.1 hz.1)
  have hr (z : S.carrier × Y) (hz : z ∈ c.U ×ˢ Set.univ) : f (q z) = z := by
    refine Prod.ext (he z hz) ?_
    have h := c.inverse (q z) ((he z hz).symm ▸ hz.1)
    rw [he z hz] at h
    let p := i.inc (c.sectionMap z.1)
    obtain ⟨g,hg,hy⟩ := (Q.orbits p _ p z.2).mp h
    obtain ⟨l,_,hl⟩ := π.torsor p p rfl
    have hh : g = 1 := (hl _ hg.symm).trans (hl _ (π.rightOne _)).symm
    rw [hh,one_smul] at hy
    exact hy
  let e : OpenPartialHomeomorph X (S.carrier × Y) := {
    toFun := f
    invFun := q
    source := Q.f ⁻¹' c.U
    target := c.U ×ˢ Set.univ
    map_source' := fun _ h => ⟨h,trivial⟩
    map_target' := fun z h => by rw [Set.mem_preimage,he z h]; exact h.1
    left_inv' := c.inverse
    right_inv' := hr
    open_source := c.op.preimage Q.holF.continuous
    open_target := c.op.prod isOpen_univ
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := hq.continuousOn }
  exact ⟨c.U,e,hx ▸ hc,Cartesian.trivialization_of_smooth c.op rfl rfl (fun _ _ => rfl) hf hq⟩

/-- The complex bundle underlying the associated quotient, in the exact
tangent and smooth-trivialization conventions of the degree theory. -/
def associatedBundle : ComplexFiberBundleOver S.model E X S.carrier Y :=
  Graphs.Suspension.HolomorphicSubmersion.bundle Q.f Q.holF (bundle_data Q i).1
    (smooth_of_complex (holomorphic_smooth Q.holF)) (bundle_data Q i).2

variable {Ω : TwoForm E Y} [LieGroup 𝓘(ℝ,K) ∞ J] [CompactSpace J] [T2Space J]
  [IsManifold 𝓘(ℝ,W) ∞ R] [FiniteDimensional ℝ K] [FiniteDimensional ℝ W]
  (hs : i.split)
  (hp : ∀ (y : Y) (v : E), v ≠ 0 → 0 < val Ω y ![v,Complex.I • v])
  {n : ℕ} (hn : 0 < n) (M : Bochner.Line.Atlas E Y) (hM : Anticanonical M n) (hc : M.c₁ = Ω)
  (hinv : ∀ (k : J) y v w, val Ω (i.hom k • y)
      ![D E E (fun t => i.hom k • t) y v,D E E (fun t => i.hom k • t) y w] = val Ω y ![v,w])
  [MeasurableSpace S.model] [BorelSpace S.model]
  [MeasurableSpace S.carrier] [BorelSpace S.carrier] [CompactSpace S.carrier] [Nonempty S.carrier]
  (ΩS : TwoForm S.model S.carrier) (hΩS : Subfibrations.Hermitian (baseComplex S.model S.carrier) ΩS)

include hs hp hn hM hc hinv in
/-- The last paragraph of Example 3.7 for an associated holomorphic
quotient. Identification of the polarizing line with the anticanonical
power is made in the model determinant frames. -/
theorem degree_from_quotient (hdim : 0 < Module.finrank ℂ B)
    (hclosed : ClosedPowerOn ΩS (Module.finrank ℂ B - 1)) :
    ∃ (F : ComplexFiberBundleOver S.model E X S.carrier Y) (base : Q.f = F.f)
      (d : QuotientDbar F) (hd : RealizesDbar F d)
      (g : FiberwiseKahlerMetric F) (L : PrincipalConnection π)
      (L' : PrincipalConnection i.bundle) (H₀ : RealConnection B E F.f),
      Isometric Q i base g Ω ∧
      (∀ r v, L.form (i.inc r) (i.di r v) = i.dhom (L'.form r v)) ∧
      (∀ r v, L.form (i.inc r) v = 0 ↔ v ∈ i.space r) ∧
      (∀ x b, H₀.lift x b = (associatedFamily Q L x).val b) ∧
      ∃ (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth)
        (N : Bochner.Line.Atlas (S.model × E) X),
        N.U = (fun x => (C.atPoint x).e.source) ∧
        (∀ j k x, N.g j k x = jacobian C j k x ^ n) ∧
        SmoothTwo N.c₁ ∧ ClosedTwo N.c₁ ∧ TypeEleven (baseComplex A X) N.c₁ ∧
        ExactTwo (N.c₁ - (n : ℝ) • (detAtlas C hC hd g).c₁) ∧
        Restricts Q i Ω N.c₁ ∧
        Induces g H₀ (fun x => bilinear (val N.c₁ x)) ∧ PreservesFiberForm g H₀ ∧
        Reduction.Symplectic F.f (fun x b => H₀.lift x b) N.c₁ ∧
        ∀ (D : BaseCover (dolbeaultJ F d)) (hD : D.toCover.Smooth) (k : FiberwiseKahlerMetric F)
          (u : SmoothSection B E F.f),
          wedgeDegree ΩS hΩS (sectionForm u (fun x => bilinear (val N.c₁ x))) =
            (n : ℝ) * tangentDegree D hD hd k ΩS hΩS u := by
  refine ⟨associatedBundle Q i,rfl,?_⟩
  exact associated_polarization Q i (F := associatedBundle Q i) rfl (fun _ _ => rfl)
    hs hp hn M hM hc hinv ΩS hΩS hdim hclosed

end NonlinearBKNMorphism.Polarized.Principal
