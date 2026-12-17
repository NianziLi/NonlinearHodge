import ComplexFiberBundle.Geometry.HodgeVariation.SmoothHodgeBundle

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
    (L : ComplexLieChart e)


open SmoothModel Isom
namespace Relative


/-- The given projective family and connected semisimple group.
The bundle comparison is smooth in both directions in the
geometric quotient charts. The products commute over the base and
the actual product derivative is invertible in every holomorphic
de Rham product, with arbitrary choice of center. -/
theorem smoothHodgeComparison (ss : SemisimpleGroup G) :
    let R := chosen A genus L
    let c := coordinates A genus L
    let legal := compatible A genus L
    ∀ (H : ∀ s, Center ss R s ≃ FiberSpace L (curveCoordinates A) s)
      {Y : ∀ s, bundleLabels A genus L s ss → Type l}
      (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
        Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (c s b)
          (hodgeGroup L) 1 ≃ Y s δ)
      (K : Subgroup G) (σ : Cartan L K),
    FixedHodge ss R H K σ →
    FixedInjective ss R K σ →
    CharacterValues ss R c χ σ.adjoint K →
    Background ss R c χ K σ →
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (F x).val.1 = x.1) ∧
        (∀ s x, F ⟨s,x⟩ = (H s x).val) ∧
        (∀ s (y : FiberSpace L (curveCoordinates A) s), F.symm y.val = ⟨s,(H s).symm y⟩) ∧
        SmoothAtlas ss R m ∧ SmoothEquivalence ss R m F.toEquiv ∧ Products ss R m F.toEquiv ∧
        ∀ s, let J := (legal s).originalMap ss (χ s) (H s)
             (∀ z, F (put ss R m s z) = (J z).val) ∧
             ProductDerivative J ((R s).actualPlots ss) ((R s).projection ss) := by
  intro R c legal H Y χ K σ hh hi hv bg
  obtain ⟨m,F,hF,hf,hg,hj⟩ :=
    relativeHodgeHomeomorphism A genus L ss H χ K σ hh hi hv bg
  let _ := naturalTopology ss R m
  have hs := smooth_in_original ss R c legal H χ K σ hh hv bg
  have hS := smooth_both ss R m F.toEquiv
    (onOriginal ss R c (changesOf R c legal) H χ) hs (fun s => (hj s).2.2)
  have hA := is_atlas ss R m F.toEquiv hS (fun s => (bg s).2.2.2.2) (fun s => (hj s).1)
  obtain ⟨_,_,hd⟩ := totalHodgeDifferential A genus L ss H χ K σ hh hi hv bg
  exact ⟨m,F,hF,hf,hg,hA,hS,products ss R m F hF,fun s => ⟨(hj s).2.2,(hd s).2⟩⟩

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
