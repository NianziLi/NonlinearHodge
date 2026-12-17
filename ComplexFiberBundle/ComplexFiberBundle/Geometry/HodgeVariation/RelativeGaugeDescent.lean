import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonGluing
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonMatch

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

variable {A genus L} (ss : SemisimpleGroup G) (R : ∀ s, RadialCoordinates A genus L s)
    {κ : S → Type w} (c : ∀ s, (R s).Base → κ s → OpenPartialHomeomorph (CurveFiber f s) ℂ)




variable {Y : ∀ s, bundleLabels A genus L s ss → Type l}
    (χ : ∀ s (δ : bundleLabels A genus L s ss) b,
      Marked.GoodFiber (ℂ × Coord (LieCharts.ofComplex e L).dim) (rep δ).A (RadialCoordinates.fiberCharts (c s) b)
        (hodgeGroup L) 1 ≃ Y s δ)
    (h : ∀ s, (R s).center ss (c s) ≃ FiberSpace L (curveCoordinates A) s)
    (adjoint : Coord (LieCharts.ofComplex e L).dim → Coord (LieCharts.ofComplex e L).dim) (K : Subgroup G)

variable (hc : OnEachCurve ss R c h adjoint K)
    (hv : CharacterValues ss R c χ adjoint K)
    (hi : FiberInjective ss R c adjoint K)


/-- Opens are tested on the classifying plots in the original
relative Higgs quotients, using the actual gauge relation. -/
abbrev openTopology (m : Matched ss R c) : TopologicalSpace (Dol ss R c) :=
  Gluing.topology (fun s => (R s).plots ss (c s)) (includePoint ss R c m)

variable (hs : ∀ s, SmoothInCharts ((R s).comparison ss (c s) (χ s) (h s))
      ((R s).plots ss (c s)))
    (hd : ∀ s z, ∃ C : GeometricChart ((R s).plots ss (c s)), z ∈ range C.c)

include hc hv hi hs hd in
theorem global_map :
    ∃ m : Matched ss R c,
      let _ := openTopology ss R c m
      ∃ H : Dol ss R c ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (H x).val.1 = x.1) ∧
        (∀ s x, H ⟨s,x⟩ = (h s x).val) ∧
        (∀ s (y : FiberSpace L (curveCoordinates A) s), H.symm y.val = ⟨s,(h s).symm y⟩) ∧
        ∀ s, let _ := familyTopology ((R s).plots ss (c s))
          Topology.IsOpenEmbedding (includePoint ss R c m s) ∧
          range (includePoint ss R c m s) = {x | x.1 ∈ (R s).N.domain} ∧
          ∀ z, H (includePoint ss R c m s z) =
            ((R s).comparison ss (c s) (χ s) (h s) z).val := by
  let m := gauge_identification ss R c χ h adjoint K hc hv hi
  let _ := openTopology ss R c m
  have he := comparison_open ss R c χ h adjoint K hc hv hi m
  obtain ⟨H,hH,hj⟩ := Gluing.glued (fun s => (R s).plots ss (c s))
    (includePoint ss R c m) (fun s => (R s).N.domain)
    (fun s => (R s).comparison ss (c s) (χ s) (h s)) (comparison ss R c h)
    (fun s => (R s).N.isOpen) (fun s => ⟨s,(R s).N.mem⟩) hs hd he
  refine ⟨m,H,?_,?_,?_,?_⟩
  · intro x
    change (H.toEquiv x).val.1 = _
    rw [hH,comparison_over]
  · intro s x
    change H.toEquiv ⟨s,x⟩ = _
    rw [hH,comparison_fiber]
  · intro s y
    change H.toEquiv.symm y.val = _
    rw [hH,comparison_inverse]
  · intro s
    refine ⟨(hj s).1,?_,?_⟩
    · rw [(hj s).2]
      ext x
      exact iff_of_eq (congrArg (fun b => b ∈ (R s).N.domain) (comparison_over ss R c h x))
    · intro z
      change H.toEquiv _ = _
      rw [hH,he]

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
