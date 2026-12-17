import ComplexFiberBundle.Geometry.HodgeVariation.IntrinsicCharacterMetric
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothSliceEnergy
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeBranchCharts
import ComplexFiberBundle.Geometry.HodgeVariation.ChosenJointAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedMarkedPairs

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w l uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace Relative

variable (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)

private theorem smooth_at_origin (ss : SemisimpleGroup G)
    (H : ∀ s, Center ss (chosen A genus L) s ≃ FiberSpace L (curveCoordinates A) s)
    (K : Subgroup G) (σ : Cartan L K) (hh : FixedHodge ss (chosen A genus L) H K σ)
    (s : S) : RadialCoordinates.Compatible.AtOrigin (R := chosen A genus L s)
      ss (H s) K σ := by
  intro δ x
  exact (hh s ⟨⟨δ,⟨s,(chosen A genus L s).N.mem⟩,x⟩,rfl⟩ _).mp rfl

/-- Global regularity of the energy represented by the squared Higgs norm.
Use the marking centered at the given de Rham point. The smooth local
identification in the opposite direction is used only on its germ. -/
theorem smooth_character_energy (ss : SemisimpleGroup G) :
    let R := chosen A genus L
    let c := coordinates A genus L
    let legal := compatible A genus L
    ∀ (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
      {Y : ∀ s, bundleLabels A genus L s ss → Type l}
      (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
        Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
          (hodgeGroup L) 1 ≃ Y s δ)
      (K : Subgroup G) (σ : Cartan L K),
    ∀ hh : FixedHodge ss R H K σ,
    FixedInjective ss R K σ →
    ∀ hv : CharacterValues ss R c χ σ.adjoint K,
    Background ss R c χ K σ →
    (∀ s, (R s).FixedFibers ss) →
    (∀ s (δ : bundleLabels A genus L s ss),
      let hg := (LieCharts.ofComplex e L).complexSemisimple ss
      let P := toModel (SmoothModel.rep δ).pr
      ∃ (O : FiniteSlices.{uO,_} (Representatives.ambient hg (c s) P))
        (h : ChosenJointAtlas.{u,v,uE,uO} A genus L ss s δ O),
          (legal s).SmoothSlices ss (χ s) (H s) K σ
            (smooth_at_origin A genus L ss H K σ hh s) (hv s) δ O h.charts) →
    ∀ (E : DifferentialModuli.SmoothPart L (curveCoordinates A) → ℝ),
      (∀ s, (legal s).SignedNorm ss K σ E) → SmoothEnergy E := by
  intro R c legal H Y χ K σ hh hi hv bg hF ct E hE B b
  obtain ⟨m,_,_,_,h⟩ := normalized_marked_pairs A genus L ss H χ K σ hh hi hv bg
  let s := (B.c b).1
  let J := (legal s).negMap ss (χ s) (H s)
  let z : Part L A (R s).N.domain := ⟨chartPoint B b,(R s).N.mem⟩
  let x := J.symm z
  have hx : J x = z := J.apply_symm_apply z
  have hproj (y : (R s).actual ss) : (J y).val.val.1 = (R s).projection ss y :=
    onOriginal_base ss R c (changesOf R c legal) H χ s
      (scalePatch ss R (neg_ne_zero.mpr factor_nonzero) s y)
  obtain ⟨q⟩ := (h s).2.2 s (R s).N x (by rw [← hproj,hx]; exact z.property)
  let _ := (R s).top
  have hat := smooth_at_origin A genus L ss H K σ hh s
  have hχ : RadialCoordinates.Compatible.CharacterTest
      (R := R s) (c := c s) ss (χ s) K σ := hv s
  have hp := (legal s).normalized_plot ss (χ s) (H s) K σ hat hχ (bg s).2.1 (bg s).1
  have hsm := smooth_in_original ss R c legal H χ K σ hh hv bg s
  have hhx : SmoothInCharts J ((R s).actualPlots ss) :=
    smooth_precompose A L _ _ (scaled_patch_iff ss R (neg_ne_zero.mpr factor_nonzero) s) _ hsm
  have hpt : chartPoint B b = (J (q.C.c q.a)).val := by
    rw [q.point,hx]
  obtain ⟨g,dg,he⟩ := (legal s).smooth_slice_energy
    ss (χ s) (H s) q K σ hat hχ hp (fun δ => by
      obtain ⟨O,h,hct⟩ := ct s δ
      exact ⟨branch_charts ss R c legal χ K σ bg s (hF s) δ,O,h.charts,hct⟩) E (hE s)
  exact smooth_energy_at hhx q.C q.a dg he hpt

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
