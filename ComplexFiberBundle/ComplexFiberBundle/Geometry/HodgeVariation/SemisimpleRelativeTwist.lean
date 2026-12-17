import ComplexFiberBundle.Geometry.HodgeVariation.CTWBranchTwist
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open OrbitDefect OrbitDefect.BundleTypes
universe u v w l uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e}

open SmoothModel Isom
namespace Relative


variable (A : SmoothProjectiveCurves f)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (L : ComplexLieChart e)



def SemisimpleTwist (ss : SemisimpleGroup G) : Prop :=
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
    (∀ s, RadialCoordinates.Compatible.CTWAtlas.{u,v,_,uE,uO} (legal s) ss (χ s) (H s)) →
    ∃ m : Identified ss R,
      let _ := naturalTopology ss R m
      ∃ F : Total ss R ≃ₜ DifferentialModuli.SmoothPart L (curveCoordinates A),
        (∀ x, (F x).val.1 = x.1) ∧ ScalarReadout ss R σ (neg_ne_zero.mpr factor_nonzero) F ∧
        ∀ s,
          let J := (scalePatch ss R (neg_ne_zero.mpr factor_nonzero) s).trans
            ((legal s).originalMap ss (χ s) (H s))
          let _ := familyTopology ((R s).actualPlots ss)
          Topology.IsOpenEmbedding (put ss R m s) ∧
          (∀ z, F (put ss R m s z) = (J z).val) ∧
          ∀ x : (R s).actual ss,
            ∃ q : MarkedPair J ((R s).actualPlots ss) ((R s).projection ss) (R s).N x,
              RadialCoordinates.Compatible.BranchTwist.{u,v,_,uE,uO} (legal s) ss (χ s) (H s) q

theorem semisimple_twist (ss : SemisimpleGroup G) :
    SemisimpleTwist.{u,v,l,uE,uO} A genus L ss := by
  unfold SemisimpleTwist
  intro R c legal H Y χ K σ hh hi hv bg ct
  obtain ⟨m,F,hb,hr,h⟩ := normalized_marked_pairs A genus L ss H χ K σ hh hi hv bg
  let _ := naturalTopology ss R m
  refine ⟨m,F,hb,hr,?_⟩
  intro s J _
  obtain ⟨ho,he,hm⟩ := h s
  refine ⟨ho,he,?_⟩
  intro x
  have hmem : (R s).projection ss x ∈ (R s).N.domain := x.snd.fst.property
  obtain ⟨q⟩ := hm s (R s).N x hmem
  let _ := (R s).top
  have hx : RadialCoordinates.Compatible.AtOrigin (R := R s) ss (H s) K σ := by
    intro δ x
    exact (hh s ⟨⟨δ,⟨s,(R s).N.mem⟩,x⟩,rfl⟩ _).mp rfl
  have hχ : RadialCoordinates.Compatible.CharacterTest (R := R s) (c := c s)
      ss (χ s) K σ := hv s
  have hp := (legal s).normalized_plot ss (χ s) (H s) K σ hx hχ (bg s).2.1 (bg s).1
  exact ⟨q,(legal s).branch_twist ss (χ s) (H s) q hp (ct s)⟩

end Relative
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
