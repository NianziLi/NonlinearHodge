import NonlinearBKNMorphism.Algebra.LieTheory.UnitChartBracket

/-!
Li–Sheng, Associated bundles, Definition 2.34. These identity-chart
calculations give the regularity of restriction and of a homomorphism
obtained by continuation. Smoothness of a real homomorphism follows
by differentiating its translation identity and iterating that identity.
-/

noncomputable section

open Set Filter Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension

namespace ComplexFiberBundle.Algebra.LieGroups.CentralExtension

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

def shiftCoordinates (X : Type*) [TopologicalSpace X]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace X G]
    (x : G) (p : X × X) : X :=
  chartAt X (1 : G) (((chartAt X x).symm p.1)⁻¹ * (chartAt X x).symm p.2)

theorem shiftSmooth (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace X G]
    [LieGroup 𝓘(𝕜,X) ∞ G] (x : G) :
    ContDiffAt 𝕜 ∞ (shiftCoordinates X x) (chartAt X x x,chartAt X x x) := by
  have l : ContMDiff ((𝓘(𝕜,X)).prod (𝓘(𝕜,X))) 𝓘(𝕜,X) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have r : ContMDiff ((𝓘(𝕜,X)).prod (𝓘(𝕜,X))) 𝓘(𝕜,X) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  exact pairCoordinates 𝕜 X (fun p : G × G => p.1⁻¹ * p.2)
    (l.inv.mul r) x x 1 (inv_mul_cancel _)

theorem smoothUnitDerivative (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [ChartedSpace X G] [ChartedSpace Y H] (f : G → H)
    (hf : ContMDiff 𝓘(𝕜,X) 𝓘(𝕜,Y) ∞ f) (h1 : f 1 = 1) :
    HasFDerivAt (unitExpression X Y f)
      (fderiv 𝕜 (unitExpression X Y f) (unitPoint X G)) (unitPoint X G) := by
  have h := hf (1 : G)
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z,rfl⟩)
  change ContDiffAt 𝕜 ∞ (fun z : X => chartAt Y (f 1)
    (f ((chartAt X (1 : G)).symm z))) (unitPoint X G) at d
  rw [h1] at d
  exact (d.differentiableAt (by decide)).hasFDerivAt

theorem holUnitDerivative (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P H : Type*} [Group P] [Group H] [TopologicalSpace P] [TopologicalSpace H]
    [ChartedSpace E P] [ChartedSpace F H] (g : P →* H)
    (hg : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) g) :
    HasFDerivAt (unitExpression E F g)
      (fderiv ℂ (unitExpression E F g) (unitPoint E P)) (unitPoint E P) := by
  have h := hg (1 : P)
  have d := h.2.differentiableAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨trivial,⟨z,rfl⟩⟩)
  change DifferentiableAt ℂ (fun z : E => chartAt F (g 1)
    (g ((chartAt E (1 : P)).symm z))) (unitPoint E P) at d
  rw [map_one] at d
  exact d.hasFDerivAt

theorem composeUnits {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G P H : Type*} [Group G] [Group P] [Group H]
    [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace H]
    [ChartedSpace X G] [ChartedSpace E P] [ChartedSpace F H]
    {f : G → P} {g : P → H} {D : X →L[𝕜] E} {B : E →L[𝕜] F}
    (cf : ContinuousAt f 1) (h1 : f 1 = 1)
    (df : HasFDerivAt (unitExpression X E f) D (unitPoint X G))
    (dg : HasFDerivAt (unitExpression E F g) B (unitPoint E P)) :
    HasFDerivAt (unitExpression X F (fun x => g (f x))) (B.comp D) (unitPoint X G) := by
  let e := chartAt X (1 : G)
  let k := chartAt E (1 : P)
  have he : (1 : G) ∈ e.source := mem_chart_source X _
  have hk : (1 : P) ∈ k.source := mem_chart_source E _
  have h : unitExpression X E f (unitPoint X G) = unitPoint E P := by
    change k (f (e.symm (e 1))) = k 1
    rw [e.left_inv he,h1]
  have dg' : HasFDerivAt (unitExpression E F g) B
      (unitExpression X E f (unitPoint X G)) := by rw [h]; exact dg
  refine (dg'.comp _ df).congr_of_eventuallyEq ?_
  have t : Tendsto (fun y => f (e.symm y)) (𝓝 (unitPoint X G)) (𝓝 (1 : P)) :=
    (tendValue cf h1).comp (backAt e he)
  filter_upwards [t (k.open_source.mem_nhds hk)] with y hy
  change f (e.symm y) ∈ k.source at hy
  change chartAt F (1 : H) (g (f (e.symm y))) =
    chartAt F (1 : H) (g (k.symm (k (f (e.symm y)))))
  rw [k.left_inv hy]

private theorem bootstrap {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : X → F} {D : X → X →L[ℝ] F} {a : X}
    (h : ∀ᶠ x in 𝓝 a, HasFDerivAt r (D x) x)
    (step : ∀ n : ℕ, ContDiffAt ℝ n r a → ContDiffAt ℝ n D a) :
    ContDiffAt ℝ ∞ r a := by
  rw [contDiffAt_infty]
  intro n
  induction n with
  | zero =>
    have hc : ContinuousOn r {x | HasFDerivAt r (D x) x} := by
      intro x hx
      exact (show HasFDerivAt r (D x) x from hx).continuousAt.continuousWithinAt
    have h0 : ContDiffOn ℝ 0 r {x | HasFDerivAt r (D x) x} := contDiffOn_zero.mpr hc
    simpa only [Nat.cast_zero] using h0.contDiffAt h
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (contDiffAt_succ_iff_hasFDerivAt (n := n)).mpr
      ⟨D, ⟨{x | HasFDerivAt r (D x) x}, h, fun _ hx => hx⟩, step n ih⟩

/-- In any chart the derivative is a product of two translation derivatives
and the fixed derivative at the identity. -/
private theorem smoothHom (X F : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace X G] [LieGroup 𝓘(ℝ,X) ∞ G]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℂ,F) ∞ H]
    (f : G →* H) (hf : Continuous f) (D : X →L[ℝ] F)
    (df : HasFDerivAt (unitExpression X F f) D (unitPoint X G)) :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hf.continuousAt,?_⟩
  let e := chartAt X x
  let e₁ := chartAt X (1 : G)
  let k := chartAt F (f x)
  let k₁ := chartAt F (1 : H)
  let a := e x
  let a₁ := e₁ 1
  let b := k (f x)
  let b₁ := k₁ 1
  let r := fun y => k (f (e.symm y))
  let S := shiftCoordinates X x
  let M := fun p : F × F => k (k.symm p.1 * k₁.symm p.2)
  have he : x ∈ e.source := mem_chart_source X _
  have he₁ : (1 : G) ∈ e₁.source := mem_chart_source X _
  have hk : f x ∈ k.source := mem_chart_source F _
  have hk₁ : (1 : H) ∈ k₁.source := mem_chart_source F _
  have hs : ContDiffAt ℝ ∞ S (a,a) := shiftSmooth ℝ X x
  have l : ContMDiff ((𝓘(ℂ,F)).prod (𝓘(ℂ,F))) 𝓘(ℂ,F) ∞
      (fun p : H × H => p.1) := contMDiff_fst
  have q : ContMDiff ((𝓘(ℂ,F)).prod (𝓘(ℂ,F))) 𝓘(ℂ,F) ∞
      (fun p : H × H => p.2) := contMDiff_snd
  have hmc : ContDiffAt ℂ ∞ M (b,b₁) :=
    pairCoordinates ℂ F (fun p : H × H => p.1 * p.2) (l.mul q)
      (f x) 1 (f x) (mul_one _)
  have hm : ContDiffAt ℝ ∞ M (b,b₁) := by
    first
    | exact hmc.restrict_scalars ℝ
    | exact hmc.restrictScalars ℝ
  let A := fun u => fderiv ℝ (fun v => M (u,v)) b₁
  let B := fun u => fderiv ℝ (fun v => S (u,v)) u
  let T := fun z => (A (r z)).comp (D.comp (B z))
  have ha : ContDiffAt ℝ ∞ A b :=
    ContDiffAt.fderiv (f := fun u v => M (u,v)) (g := fun _ => b₁)
      hm contDiffAt_const (by decide)
  have hb : ContDiffAt ℝ ∞ B a :=
    ContDiffAt.fderiv (f := fun u v => S (u,v)) (g := fun u => u)
      hs contDiffAt_id (by decide)
  have ra : r a = b := by
    change k (f (e.symm (e x))) = k (f x)
    rw [e.left_inv he]
  have tf : Tendsto (fun z => f (e.symm z)) (𝓝 a) (𝓝 (f x)) :=
    (hf.tendsto x).comp (backAt e he)
  have tr : Tendsto r (𝓝 a) (𝓝 b) := (k.continuousAt hk).tendsto.comp tf
  have cp : Continuous (fun z : F => (z,b₁)) := continuous_id.prodMk continuous_const
  have cd : Continuous (fun z : X => (z,z)) := continuous_id.prodMk continuous_id
  have dn : ∀ᶠ z in 𝓝 a, HasFDerivAt r (T z) z := by
    filter_upwards [e.open_target.mem_nhds (e.map_source he),
      tf (k.open_source.mem_nhds hk), (cd.tendsto a).eventually (diffSliceNear hs),
      ((cp.tendsto b).comp tr).eventually (diffSliceNear hm)] with z hz htz hsz hmz
    let w := fun y => (e.symm z)⁻¹ * e.symm y
    have wz : w z = 1 := inv_mul_cancel _
    have tw : Tendsto w (𝓝 z) (𝓝 (1 : G)) :=
      tendValue (continuousAt_const.mul (e.symm.continuousAt hz)) wz
    have twf : Tendsto (fun y => f (w y)) (𝓝 z) (𝓝 (1 : H)) :=
      (tendValue hf.continuousAt (map_one f)).comp tw
    have sz : S (z,z) = a₁ := congrArg e₁ wz
    have uz : unitExpression X F f (S (z,z)) = b₁ := by
      rw [sz]
      change k₁ (f (e₁.symm (e₁ 1))) = k₁ 1
      rw [e₁.left_inv he₁,map_one]
    have ds : HasFDerivAt (fun y => S (z,y)) (B z) z := hsz.hasFDerivAt
    have du : HasFDerivAt (unitExpression X F f) D (S (z,z)) := by
      rw [sz]
      exact df
    have dm : HasFDerivAt (fun v => M (r z,v)) (A (r z))
        (unitExpression X F f (S (z,z))) := by
      rw [uz]
      exact hmz.hasFDerivAt
    refine (dm.comp z (du.comp z ds)).congr_of_eventuallyEq ?_
    filter_upwards [tw (e₁.open_source.mem_nhds he₁),
      twf (k₁.open_source.mem_nhds hk₁)] with y hy hy'
    change f (e.symm z) ∈ k.source at htz
    change w y ∈ e₁.source at hy
    change f (w y) ∈ k₁.source at hy'
    change k (f (e.symm y)) = k (k.symm (k (f (e.symm z))) *
      k₁.symm (k₁ (f (e₁.symm (e₁ (w y))))))
    rw [k.left_inv htz,e₁.left_inv hy,k₁.left_inv hy',← map_mul]
    change k (f (e.symm y)) = k (f (e.symm z * ((e.symm z)⁻¹ * e.symm y)))
    rw [mul_inv_cancel_left]
  have hr : ContDiffAt ℝ ∞ r a := by
    refine bootstrap dn ?_
    intro n ih
    have aa : ContDiffAt ℝ n A (r a) := by
      rw [ra]
      exact contDiffAt_infty.mp ha n
    have bb : ContDiffAt ℝ n B a := contDiffAt_infty.mp hb n
    have cc : ContDiffAt ℝ n (fun _ : X => D) a := contDiffAt_const
    exact (aa.comp a ih).clm_comp (cc.clm_comp bb)
  exact hr.contDiffWithinAt

theorem smoothRestriction (X E F : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P H : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [ChartedSpace E P] [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [LieGroup 𝓘(ℂ,F) ∞ H] (L : Subgroup P) [ChartedSpace X L]
    [LieGroup 𝓘(ℝ,X) ∞ L] (hj : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype)
    (g : P →* H) (hg : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) g) :
    ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ (g.comp L.subtype) := by
  have dj := smoothUnitDerivative ℝ X E L.subtype hj (map_one L.subtype)
  have dg := (holUnitDerivative E F g hg).restrictScalars ℝ
  have d := composeUnits hj.continuous.continuousAt (map_one L.subtype) dj dg
  exact smoothHom X F (g.comp L.subtype) (hg.continuous.comp hj.continuous) _ d

theorem holomorphicFromUnit (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P H : Type*} [Group P] [TopologicalSpace P] [ChartedSpace E P]
    [LieGroup 𝓘(ℂ,E) ∞ P] [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [LieGroup 𝓘(ℂ,F) ∞ H] (g : P →* H)
    (h : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) g 1) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) g := by
  intro x
  have a : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun _ : P => x⁻¹) := by
    apply contMDiff_const
  have b : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (fun y : P => y) := contMDiff_id
  have c : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (fun _ : H => g x) := by
    apply contMDiff_const
  have d : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (fun y : H => y) := contMDiff_id
  have h' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) g (x⁻¹ * x) := by
    rw [inv_mul_cancel]
    exact h
  have t : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (fun y => g x * g (x⁻¹ * y)) x :=
    ((c.mul d).mdifferentiable (by decide) (g (x⁻¹ * x))).comp x
      (h'.comp x ((a.mul b).mdifferentiable (by decide) x))
  have eq : (fun y => g x * g (x⁻¹ * y)) = (g : P → H) := by
    funext y
    rw [← map_mul,mul_inv_cancel_left]
  rw [eq] at t
  exact t

end ComplexFiberBundle.Algebra.LieGroups.CentralExtension

end
