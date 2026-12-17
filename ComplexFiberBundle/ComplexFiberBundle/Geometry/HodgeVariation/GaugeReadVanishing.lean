import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalAdjointFrames
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeReading
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

noncomputable section
open Set Filter
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {P E S G ι κ κ₀ η Z : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
  (U : FramedAtlas A j H u) (pr : Principal A D H)
  {F : Frame A} {L : LieCharts G} {a : Connection L S} {R : Set P} {adjoint : Z → Z}

private theorem read_ratio (i k : κ) (x : S) (hk : x ∈ (j.e k).source) :
    U.ratio pr i (U.sectionAt k x) * U.ratio pr k (F.value x) =
      U.ratio pr i (F.value x) := by
  unfold FramedAtlas.ratio
  rw [U.projects k x hk,F.base x,mul_assoc,mul_inv_cancel_left]

private theorem read_right (i : κ) (x : S) (hi : x ∈ (j.e i).source) (g : G) :
    U.ratio pr i (A.R g (F.value x)) = U.ratio pr i (F.value x) * g := by
  have h := U.recover pr i (F.value x) (by rwa [F.base])
  rw [F.base] at h
  apply U.ratio_eq pr hi
  rw [← pr.act,h]

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

/-- Read the same adjoint section first in a holomorphic frame and then
in the pointwise frame of the flat connection. Constancy along each
local horizontal section is exactly the transport equation in this frame. -/
theorem gauge_read_vanishing {u' : FixedTensor ι E Z} (hc : ComplexSemisimple H e)
    (hread : Interprets A u' R H e adjoint a F)
    (hzero : ∀ f : S → Z, (∀ x, ∀ᶠ y in 𝓝 x, adjointAt H e (a.val x y) (f x) = f y) →
      ∀ x, f x = 0) :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∀ s : Sec (U.asAdjoint pr hc),
      (∀ (i : κ) (x : S), x ∈ (j.e i).source → ∀ f : S → P,
        (∀ᶠ y in 𝓝 x, A.π (f y) = y) → (∀ᶠ y in 𝓝 x, FlatAt A u' R H e adjoint f y) →
        ∀ᶠ y in 𝓝 x, adjointAt H e (U.ratio pr i (f y))⁻¹ (s.val i (j.e i y)) =
          adjointAt H e (U.ratio pr i (f x))⁻¹ (s.val i (j.e i x))) → s = 0 := by
  let := hc.chartRing
  let := hc.chartAlgebra
  intro s hs
  choose k hk using j.cover
  let w (x : S) := adjointAt H e (U.ratio pr (k x) (F.value x))⁻¹
    (s.val (k x) (j.e (k x) x))
  have hw (i) (x) (hi : x ∈ (j.e i).source) :
      adjointAt H e (U.ratio pr i (F.value x))⁻¹ (s.val i (j.e i x)) = w x := by
    have h := s.property.2.2 i (k x) x hi (hk x)
    change s.val i (j.e i x) = (1 : ℂ) •
      adjointAt H e (U.ratio pr i (U.sectionAt (k x) x)) (s.val (k x) (j.e (k x) x)) at h
    rw [h,one_smul,← read_ratio U pr i (k x) x (hk x),mul_inv_rev,
      hc.adjoint_product,ContinuousLinearMap.comp_apply,hc.adjoint_inverse]
  have hp (x) : ∀ᶠ y in 𝓝 x, adjointAt H e (a.val x y) (w x) = w y := by
    let f (y) := A.R (a.val x y) (F.value y)
    have hf (y) : A.π (f y) = y := F.fiber y _
    have hfx : f x = A.R 1 (F.value x) := by unfold f; rw [a.property.1 x]
    have hd : ∀ᶠ y in 𝓝 x, A.π (f y) = y := Eventually.of_forall hf
    have ht := (hread f x 1 hfx hd).mpr
      (Eventually.of_forall fun y => by rw [mul_one])
    let i := k x
    have hi : x ∈ (j.e i).source := hk x
    filter_upwards [hs i x hi f hd ht,(j.e i).open_source.eventually_mem hi] with y hy hy'
    rw [hfx,F.one,hw i x hi,show f y = A.R (a.val x y) (F.value y) from rfl,
      read_right U pr i y hy',mul_inv_rev,hc.adjoint_product,ContinuousLinearMap.comp_apply,
      hw i y hy'] at hy
    rw [← hy,← ContinuousLinearMap.comp_apply,← hc.adjoint_product,mul_inv_cancel,hc.adjoint_unit]
    rfl
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · have h := (hw i _ ((j.e i).map_target hz)).trans (hzero w hp _)
    rw [(j.e i).right_inv hz] at h
    change s.val i z = 0
    apply (hc.adjointEquiv (U.ratio pr i (F.value ((j.e i).symm z)))⁻¹).injective
    rw [map_zero]
    exact h
  · exact s.property.1 i z hz

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
