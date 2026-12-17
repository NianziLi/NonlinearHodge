import ComplexFiberBundle.Geometry.HodgeVariation.UnitSectionSymbol
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothIntoGroup

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open TensorJet FramedJet BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η Z : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)
    (h : FrameAtlas.Compatible A (U.chartFamily pr))

/-- The group part of the unit chart is multiplied on the right by the
element at which we want to express the vector. -/
def spread (H : Charts G Z η) (e a : η) (p : (ℂ × Z) × Z) : ℂ × Z :=
  (p.1.1,H.c a ((H.c e).symm p.1.2 * (H.c a).symm p.2))

def extended (H : Charts G Z η) (e : η) (w : κ → ℂ → ℂ) (r : κ → ℂ → Z)
    (i : κ × η × G) (y : ℂ × Z) : ℂ × Z :=
  fderiv ℝ (spread H e i.2.1) (axis H e y.1,y.2) ((w i.1 y.1,r i.1 y.1),0)

variable (hc : ComplexSemisimple H e)

include hc in
theorem spread_smooth [FiniteDimensional ℂ Z] (a : η) (z : ℂ) (v : Z)
    (hv : v ∈ (H.c a).target) : ContDiffAt ℝ ∞ (spread H e a) (axis H e z,v) := by
  let p := (axis H e z,v)
  have h₁ : ProductChart.Into H (fun q : (ℂ × Z) × Z => (H.c e).symm q.1.2) p :=
    ProductChart.into_inverse contDiffAt_fst.snd ((H.c e).map_source hc.identityChart)
  have h₂ : ProductChart.Into H (fun q : (ℂ × Z) × Z => (H.c a).symm q.2) p :=
    ProductChart.into_inverse contDiffAt_snd hv
  have ht : (H.c e).symm p.1.2 * (H.c a).symm p.2 ∈ (H.c a).source := by
    change (H.c e).symm (H.c e 1) * (H.c a).symm v ∈ _
    rw [(H.c e).left_inv hc.identityChart,one_mul]
    exact (H.c a).map_target hv
  exact contDiffAt_fst.fst.prodMk ((ProductChart.Into.mul hc h₁ h₂).2 a ht)

include hc in
theorem extended_smooth [FiniteDimensional ℂ Z] (W : TangentField j)
    (r : κ → ℂ → Z)
    (hr : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (r i) z) :
    ∀ i, ContDiffOn ℝ ∞ (extended H e W.v r i) ((U.frameAtlas pr h).c i).target := by
  rintro ⟨i,a,g⟩ y hy
  have hz : y.1 ∈ (j.e i).target := hy.1
  have hv : y.2 ∈ (H.c a).target := hy.2
  have df := (spread_smooth hc a y.1 y.2 hv).fderiv_right (m := ∞) (by simp)
  have hs : ContDiffAt ℝ ∞ (fun q : ℂ × Z => (axis H e q.1,q.2)) y :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have ht : ContDiffAt ℝ ∞ (fun q : ℂ × Z => ((W.v i q.1,r i q.1),(0:Z))) y :=
    (((W.smooth i _ hz).comp y contDiffAt_fst).prodMk
      ((hr i _ hz).comp y contDiffAt_fst)).prodMk contDiffAt_const
  exact ((df.comp y hs).clm_apply ht).contDiffWithinAt

include hc in
/-- Change from the translated identity chart at p to an arbitrary
group chart belonging to the same principal section. -/
theorem carry_to_chart [FiniteDimensional ℂ Z] (w : κ → ℂ → ℂ) (r : κ → ℂ → Z)
    (i : κ) (a : η) (g : G) (p : P)
    (hp : p ∈ ((U.frameAtlas pr h).c (i,a,g)).source) :
    (U.frameAtlas pr h).carry (U.centered pr e i p) (i,a,g) p
      (w i (j.e i (A.π p)),r i (j.e i (A.π p))) =
      extended H e w r (i,a,g) ((U.frameAtlas pr h).c (i,a,g) p) := by
  let B := U.frameAtlas pr h
  let t := U.ratio pr i p
  let z := j.e i (A.π p)
  let v := H.c a (t * g⁻¹)
  have hz : z ∈ (j.e i).target := (j.e i).map_source hp.1
  have ht : t * g⁻¹ ∈ (H.c a).source := hp.2
  have hv : v ∈ (H.c a).target := (H.c a).map_source ht
  let f := B.c (i,a,g) ∘ (B.c (U.centered pr e i p)).symm
  let k : ℂ × Z → (ℂ × Z) × Z := fun y => (y,v)
  have eq : f =ᶠ[𝓝 (axis H e z)] spread H e a ∘ k := by
    have h0 : ContinuousAt Prod.fst (axis H e z) := continuousAt_fst
    filter_upwards [h0.eventually ((j.e i).open_target.eventually_mem hz)] with y hy
    change (j.e i (A.π (U.framePoint i e t y)),
      H.c a (U.ratio pr i (U.framePoint i e t y) * g⁻¹)) =
      (y.1,H.c a ((H.c e).symm y.2 * (H.c a).symm (H.c a (t * g⁻¹))))
    rw [U.framePoint_project hy,U.framePoint_ratio pr hy,
      (j.e i).right_inv hy,(H.c a).left_inv ht,mul_assoc]
  have dk := (hasFDerivAt_id (𝕜 := ℝ) (axis H e z)).prodMk
    (hasFDerivAt_const v (axis H e z))
  have d := ((spread_smooth hc a z v hv).differentiableAt (by simp)).hasFDerivAt
  have de := ((d.comp (f := k) (axis H e z) dk).congr_of_eventuallyEq eq).fderiv
  rw [Atlas.carry,U.centered_coord]
  exact DFunLike.congr_fun de (w i z,r i z)

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
