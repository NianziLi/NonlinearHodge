import NonlinearBKNMorphism.Algebra.LieTheory.InfinitesimalAction
import NonlinearBKNMorphism.Geometry.FlatBundles.HolomorphicMonodromy
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # Local multiplication and action from a holomorphic group action -/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.AssociatedHiggs

universe u

/-- Preferred complex coordinates translated so the chosen point is zero. -/
def encode (M : ComplexManifold.{u}) (x y : M.carrier) : M.model :=
  chartAt M.model x y - chartAt M.model x x

def decode (M : ComplexManifold.{u}) (x : M.carrier) (z : M.model) : M.carrier :=
  (chartAt M.model x).symm (z + chartAt M.model x x)

def centeredTarget (M : ComplexManifold.{u}) (x : M.carrier) : Set M.model :=
  (fun z => z + chartAt M.model x x) ⁻¹' (chartAt M.model x).target

theorem centeredTarget_open (M : ComplexManifold.{u}) (x : M.carrier) :
    IsOpen (centeredTarget M x) :=
  (chartAt M.model x).open_target.preimage (continuous_id.add continuous_const)

theorem zero_mem_centeredTarget (M : ComplexManifold.{u}) (x : M.carrier) :
    0 ∈ centeredTarget M x := by
  unfold centeredTarget
  rw [mem_preimage, zero_add]
  exact (chartAt M.model x).map_source (mem_chart_source _ _)

@[simp] theorem encode_center (M : ComplexManifold.{u}) (x : M.carrier) :
    encode M x x = 0 := sub_self _

@[simp] theorem decode_zero (M : ComplexManifold.{u}) (x : M.carrier) :
    decode M x 0 = x := by
  unfold decode
  rw [zero_add,(chartAt M.model x).left_inv (mem_chart_source _ _)]

theorem decode_encode (M : ComplexManifold.{u}) {x y : M.carrier}
    (h : y ∈ (chartAt M.model x).source) : decode M x (encode M x y) = y := by
  unfold decode encode
  rw [sub_add_cancel,(chartAt M.model x).left_inv h]

theorem encode_decode (M : ComplexManifold.{u}) {x : M.carrier} {z : M.model}
    (h : z ∈ centeredTarget M x) : encode M x (decode M x z) = z := by
  unfold encode decode
  rw [(chartAt M.model x).right_inv h,add_sub_cancel_right]

theorem encode_hol (M : ComplexManifold.{u}) {x y : M.carrier}
    (h : y ∈ (chartAt M.model x).source) :
    MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) (encode M x) y := by
  have d : MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) (chartAt M.model x) y :=
    (mdifferentiable_chart x).mdifferentiableAt h
  have s : DifferentiableAt ℂ (fun z : M.model => z - chartAt M.model x x) (chartAt M.model x y) :=
    differentiableAt_id.sub_const _
  exact s.mdifferentiableAt.comp y d

theorem decode_hol (M : ComplexManifold.{u}) {x : M.carrier} {z : M.model}
    (h : z ∈ centeredTarget M x) :
    MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) (decode M x) z := by
  have d : MDifferentiableAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) (chartAt M.model x).symm
      (z + chartAt M.model x x) := (mdifferentiable_chart x).mdifferentiableAt_symm h
  have s : DifferentiableAt ℂ (fun w : M.model => w + chartAt M.model x x) z :=
    differentiableAt_id.add_const _
  exact d.comp z s.mdifferentiableAt

/-- The centered preferred chart identifies the tangent model at its
center with the identity linear map. -/
theorem encode_derivative_center (M : ComplexManifold.{u}) (x : M.carrier) :
    HasMFDerivAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) (encode M x) x (ContinuousLinearMap.id ℂ M.model) := by
  let e := chartAt M.model x
  have hx := mem_chart_source M.model x
  refine ⟨(encode_hol M hx).continuousAt,?_⟩
  have h : HasFDerivAt (fun z : M.model => z - e x) (ContinuousLinearMap.id ℂ M.model) (e x) :=
    (hasFDerivAt_id _).sub_const _
  have eq : (fun z : M.model => encode M x (e.symm z)) =ᶠ[𝓝 (e x)] fun z => z - e x := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    unfold encode
    rw [e.right_inv hz]
  simpa [writtenInExtChartAt,mfld_simps,e] using! h.congr_of_eventuallyEq eq

theorem decode_derivative_zero (M : ComplexManifold.{u}) (x : M.carrier) :
    HasMFDerivAt 𝓘(ℂ,M.model) 𝓘(ℂ,M.model) (decode M x) 0 (ContinuousLinearMap.id ℂ M.model) := by
  let e := chartAt M.model x
  refine ⟨(decode_hol M (zero_mem_centeredTarget M x)).continuousAt,?_⟩
  have h : HasFDerivAt (fun z : M.model => z + e x) (ContinuousLinearMap.id ℂ M.model) 0 :=
    (hasFDerivAt_id _).add_const _
  have eq : (fun z : M.model => e (decode M x z)) =ᶠ[𝓝 0] fun z => z + e x := by
    filter_upwards [(centeredTarget_open M x).mem_nhds (zero_mem_centeredTarget M x)] with z hz
    exact e.right_inv hz
  simpa [writtenInExtChartAt,mfld_simps,e] using! h.congr_of_eventuallyEq eq

variable (G Y : ComplexManifold.{u}) [Group G.carrier] [MulAction G.carrier Y.carrier]

local notation "IG" => 𝓘(ℂ,G.model)
local notation "IY" => 𝓘(ℂ,Y.model)

def localMul (p : G.model × G.model) : G.model :=
  encode G 1 (decode G 1 p.1 * decode G 1 p.2)

def localAction (y : Y.carrier) (p : G.model × Y.model) : Y.model :=
  encode Y y (decode G 1 p.1 • decode Y y p.2)

set_option maxHeartbeats 600000 in
/-- Group multiplication in the centered coordinates is holomorphic near the identity. -/
theorem localMul_eventually_differentiable
    (mulHol : MDifferentiable (ModelWithCorners.prod IG IG) IG (fun p : G.carrier × G.carrier => p.1 * p.2)) :
    ∀ᶠ p in 𝓝 ((0 : G.model),(0 : G.model)), DifferentiableAt ℂ (localMul G) p := by
  let d := decode G 1
  let m (p : G.model × G.model) := d p.1 * d p.2
  have dc := (decode_hol G (zero_mem_centeredTarget G (1 : G.carrier))).continuousAt
  have pd : ContinuousAt (fun p : G.model × G.model => (d p.1,d p.2)) (0,0) :=
    (ContinuousAt.comp (g := d) (f := (Prod.fst : G.model × G.model → G.model))
      dc (continuous_fst.continuousAt (x := ((0 : G.model),(0 : G.model))))).prodMk
      (ContinuousAt.comp (g := d) (f := (Prod.snd : G.model × G.model → G.model))
        dc (continuous_snd.continuousAt (x := ((0 : G.model),(0 : G.model)))))
  have hm : ContinuousAt m (0,0) := (mulHol _).continuousAt.comp pd
  have hsrc : m (0,0) ∈ (chartAt G.model (1 : G.carrier)).source := by
    change d 0 * d 0 ∈ _
    simp [d,mem_chart_source]
  have n := (centeredTarget_open G (1 : G.carrier)).mem_nhds (zero_mem_centeredTarget G 1)
  filter_upwards [continuous_fst.continuousAt n,continuous_snd.continuousAt n,
    hm ((chartAt G.model (1 : G.carrier)).open_source.mem_nhds hsrc)] with p hp hq hr
  have dd₁ := (decode_hol G hp).comp p (ContinuousLinearMap.fst ℂ G.model G.model).differentiableAt.mdifferentiableAt
  have dd₂ := (decode_hol G hq).comp p (ContinuousLinearMap.snd ℂ G.model G.model).differentiableAt.mdifferentiableAt
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((encode_hol G hr).comp p ((mulHol _).comp p (dd₁.prodMk dd₂)))

set_option maxHeartbeats 600000 in
/-- The local action is jointly holomorphic near the identity and a point
of the fiber. The proof differentiates the actual action in charts. -/
theorem localAction_eventually_differentiable
    (actHol : MDifferentiable (ModelWithCorners.prod IG IY) IY (fun p : G.carrier × Y.carrier => p.1 • p.2)) (y : Y.carrier) :
    ∀ᶠ p in 𝓝 ((0 : G.model),(0 : Y.model)), DifferentiableAt ℂ (localAction G Y y) p := by
  let d := decode G 1
  let c := decode Y y
  let m (p : G.model × Y.model) := d p.1 • c p.2
  have dc := (decode_hol G (zero_mem_centeredTarget G (1 : G.carrier))).continuousAt
  have cc := (decode_hol Y (zero_mem_centeredTarget Y y)).continuousAt
  have pd : ContinuousAt (fun p : G.model × Y.model => (d p.1,c p.2)) (0,0) :=
    (ContinuousAt.comp (g := d) (f := (Prod.fst : G.model × Y.model → G.model))
      dc (continuous_fst.continuousAt (x := ((0 : G.model),(0 : Y.model))))).prodMk
      (ContinuousAt.comp (g := c) (f := (Prod.snd : G.model × Y.model → Y.model))
        cc (continuous_snd.continuousAt (x := ((0 : G.model),(0 : Y.model)))))
  have hm : ContinuousAt m (0,0) := (actHol _).continuousAt.comp pd
  have hsrc : m (0,0) ∈ (chartAt Y.model y).source := by
    change d 0 • c 0 ∈ _
    simp [d,c,mem_chart_source]
  have n := (centeredTarget_open G (1 : G.carrier)).mem_nhds (zero_mem_centeredTarget G 1)
  have ny := (centeredTarget_open Y y).mem_nhds (zero_mem_centeredTarget Y y)
  filter_upwards [continuous_fst.continuousAt n,continuous_snd.continuousAt ny,
    hm ((chartAt Y.model y).open_source.mem_nhds hsrc)] with p hp hq hr
  have dd₁ := (decode_hol G hp).comp p (ContinuousLinearMap.fst ℂ G.model Y.model).differentiableAt.mdifferentiableAt
  have dd₂ := (decode_hol Y hq).comp p (ContinuousLinearMap.snd ℂ G.model Y.model).differentiableAt.mdifferentiableAt
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((encode_hol Y hr).comp p ((actHol _).comp p (dd₁.prodMk dd₂)))

theorem localMul_leftId : (fun g => localMul G (0,g)) =ᶠ[𝓝 0] id := by
  filter_upwards [(centeredTarget_open G (1 : G.carrier)).mem_nhds (zero_mem_centeredTarget G 1)] with g hg
  change encode G 1 (decode G 1 0 * decode G 1 g) = g
  rw [decode_zero,one_mul,encode_decode G hg]

theorem localMul_rightId : (fun g => localMul G (g,0)) =ᶠ[𝓝 0] id := by
  filter_upwards [(centeredTarget_open G (1 : G.carrier)).mem_nhds (zero_mem_centeredTarget G 1)] with g hg
  change encode G 1 (decode G 1 g * decode G 1 0) = g
  rw [decode_zero,mul_one,encode_decode G hg]

/-- The germ law used to relate right-invariant fields to fundamental
fields follows from the original action law. -/
theorem localAction_assoc
    (mulHol : MDifferentiable (ModelWithCorners.prod IG IG) IG (fun p : G.carrier × G.carrier => p.1 * p.2))
    (actHol : MDifferentiable (ModelWithCorners.prod IG IY) IY (fun p : G.carrier × Y.carrier => p.1 • p.2)) (y : Y.carrier) :
    ∀ᶠ g in 𝓝 (0 : G.model),
      (fun h => localAction G Y y (localMul G (h,g),0)) =ᶠ[𝓝 (0 : G.model)]
      (fun h => localAction G Y y (h,localAction G Y y (g,0))) := by
  let d := decode G 1
  let U := (chartAt G.model (1 : G.carrier)).source
  let W := (chartAt Y.model y).source
  have d0 : d 0 = 1 := decode_zero G 1
  have cd := (decode_hol G (zero_mem_centeredTarget G (1 : G.carrier))).continuousAt
  have ca : ContinuousAt (fun g => d g • y) 0 :=
    (actHol _).continuousAt.comp (cd.prodMk continuous_const.continuousAt)
  have h1 : ∀ᶠ g : G.model in 𝓝 0, d g ∈ U := cd ((chartAt G.model _).open_source.mem_nhds
    (show d 0 ∈ U from d0.symm ▸ mem_chart_source G.model (1 : G.carrier)))
  have h2 : ∀ᶠ g : G.model in 𝓝 0, d g • y ∈ W := ca ((chartAt Y.model y).open_source.mem_nhds
    (show d 0 • y ∈ W by rw [d0,one_smul]; exact mem_chart_source _ _))
  filter_upwards [h1,h2] with g hg hy
  have cm : ContinuousAt (fun h => d h * d g) 0 :=
    (mulHol _).continuousAt.comp (cd.prodMk continuous_const.continuousAt)
  have hg' : d 0 * d g ∈ U := by rw [d0,one_mul]; exact hg
  filter_upwards [cm ((chartAt G.model _).open_source.mem_nhds hg')] with h hh
  change encode Y y (d (encode G 1 (d h * d g)) • decode Y y 0) =
    encode Y y (d h • decode Y y (encode Y y (d g • decode Y y 0)))
  rw [decode_zero,show d (encode G 1 (d h * d g)) = d h * d g from decode_encode G hh,
    decode_encode Y hy,mul_smul]

/-- The fundamental field in a fixed action chart is the chart derivative
applied to the actual tangent of the orbit. -/
theorem localAction_fundamental_chart
    (actHol : MDifferentiable (ModelWithCorners.prod IG IY) IY
      (fun p : G.carrier × Y.carrier => p.1 • p.2))
    (y : Y.carrier) :
    ∀ᶠ z in 𝓝 (0 : Y.model), ∀ ξ : G.model,
      fundamental (localAction G Y y) z ξ =
      mfderiv IY IY (encode Y y) (decode Y y z)
        (mfderiv IG IY (fun g : G.carrier => g • decode Y y z) 1 ξ) := by
  have dy := (decode_hol Y (zero_mem_centeredTarget Y y)).continuousAt
  have hsource : decode Y y 0 ∈ (chartAt Y.model y).source := by
    rw [decode_zero]
    exact mem_chart_source _ _
  obtain ⟨U,hU,oU,h0⟩ := mem_nhds_iff.mp (localAction_eventually_differentiable G Y actHol y)
  have incZ : ContinuousAt (fun z : Y.model => ((0 : G.model),z)) 0 :=
    continuous_const.continuousAt.prodMk continuous_id.continuousAt
  filter_upwards [dy ((chartAt Y.model y).open_source.mem_nhds hsource),
    incZ (oU.mem_nhds h0)] with z hz hdiff
  intro ξ
  let q (g : G.carrier) := g • decode Y y z
  have incG : MDifferentiableAt IG (ModelWithCorners.prod IG IY)
      (fun g : G.carrier => (g,decode Y y z)) 1 := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have dq : MDifferentiableAt IG IY q 1 := (actHol (1,decode Y y z)).comp (1 : G.carrier) incG
  have enc : MDifferentiableAt IY IY (encode Y y) (q 1) := by
    simpa [q] using encode_hol Y hz
  have h₀ := enc.hasMFDerivAt.comp (1 : G.carrier) dq.hasMFDerivAt
  have hh : HasMFDerivAt IG IY (encode Y y ∘ q) (decode G 1 0)
      ((mfderiv IY IY (encode Y y) (q 1)).comp (mfderiv IG IY q 1)) := by
    rw [decode_zero]
    exact h₀
  have hd : HasFDerivAt (fun g => localAction G Y y (g,z))
      (show G.model →L[ℂ] Y.model from
        (mfderiv IY IY (encode Y y) (decode Y y z)).comp (mfderiv IG IY q 1)) (0 : G.model) := by
    have H := hasMFDerivAt_iff_hasFDerivAt.mp (hh.comp (0 : G.model) (decode_derivative_zero G 1))
    change HasFDerivAt (fun g => localAction G Y y (g,z))
      (((mfderiv IY IY (encode Y y) (1 • decode Y y z)).comp (mfderiv IG IY q 1)).comp
        (ContinuousLinearMap.id ℂ G.model)) (0 : G.model) at H
    rw [one_smul] at H
    exact H
  have inc : HasFDerivAt (fun g : G.model => (g,z))
      ((ContinuousLinearMap.id ℂ G.model).prod 0) 0 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const z 0)
  have dd : HasFDerivAt (fun g => localAction G Y y (g,z)) _ (0 : G.model) :=
    HasFDerivAt.comp (f := fun g : G.model => (g,z)) 0 (hU hdiff).hasFDerivAt inc
  have H := DFunLike.congr_fun dd.fderiv.symm ξ
  exact H.trans (DFunLike.congr_fun hd.fderiv ξ)

/-- At the chart center both descriptions of the fundamental vector agree. -/
theorem localAction_fundamental_identification
    (actHol : MDifferentiable (ModelWithCorners.prod IG IY) IY
      (fun p : G.carrier × Y.carrier => p.1 • p.2))
    (y : Y.carrier) (ξ : G.model) :
    fundamental (localAction G Y y) 0 ξ =
      mfderiv IG IY (fun g : G.carrier => g • y) 1 ξ := by
  have h := (localAction_fundamental_chart G Y actHol y).self_of_nhds ξ
  change fundamental (localAction G Y y) 0 ξ =
    mfderiv IY IY (encode Y y) (decode Y y 0)
      (mfderiv IG IY (fun g : G.carrier => g • decode Y y 0) 1 ξ) at h
  rw [decode_zero, (encode_derivative_center Y y).mfderiv] at h
  exact h

/-- In the preferred group chart, the Lie bracket in the left-invariant
convention is computed by the derivative of coordinate multiplication. -/
def leftBracket (ξ η : G.model) : G.model :=
  VectorField.lieBracket ℂ (fun z => leftInvariant (localMul G) z ξ)
    (fun z => leftInvariant (localMul G) z η) 0

/-- In true group and fiber coordinates a zero principal Lie bracket
implies a zero bracket of the induced vertical fields. -/
theorem localAction_verticalCommute
    (mulHol : MDifferentiable (ModelWithCorners.prod IG IG) IG
      (fun p : G.carrier × G.carrier => p.1 * p.2))
    (actHol : MDifferentiable (ModelWithCorners.prod IG IY) IY
      (fun p : G.carrier × Y.carrier => p.1 • p.2))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) (y : Y.carrier) (a b : E → G.model)
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x)
    (principal : leftBracket G (a x) (b x) = 0) :
    VectorField.lieBracket ℂ (verticalAction (localAction G Y y) a)
      (verticalAction (localAction G Y y) b) (x,0) = 0 := by
  let := FiniteDimensional.completeSpace ℂ G.model
  obtain ⟨U,uhol,oU,hU⟩ := mem_nhds_iff.mp (localMul_eventually_differentiable G mulHol)
  obtain ⟨W,whol,oW,hW⟩ := mem_nhds_iff.mp (localAction_eventually_differentiable G Y actHol y)
  have sm : ContDiffAt ℂ 2 (localMul G) (0,0) :=
    (((MultiComplexRegularity.differentiableOn_analyticOnNhd oU
      (fun p hp => (uhol hp).differentiableWithinAt)).contDiffOn oU.uniqueDiffOn).contDiffAt
      (oU.mem_nhds hU)).of_le le_top
  have unit : localAction G Y y (0,0) = 0 := by
    simp [localAction]
  exact verticalAction_commute (localMul G) (localAction G Y y) x 0 a b oW hW
    (fun p hp => (whol hp).differentiableWithinAt) ha hb sm unit
    (localMul_leftId G) (localMul_rightId G) (localAction_assoc G Y mulHol actHol y) principal

end NonlinearHodge.PaperGeometry.AssociatedHiggs
