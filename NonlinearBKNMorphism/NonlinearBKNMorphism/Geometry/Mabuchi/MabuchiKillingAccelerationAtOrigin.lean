import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitPairingRadicalAndDescent
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Proposition 5.27, proof at the base coset, paper L2212.
The orbit library represents quotient tangent vectors in the real-form Lie
algebra. The projected adjoint calculation below uses its complex Lie chart.
We evaluate the Levi-Civita connection by the Koszul formula on fundamental
fields, whose values exhaust the quotient tangent space. -/

noncomputable section

open Filter
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart

namespace KillingAtOrigin

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable {P : LieChart G E} {K : Subgroup G}

/-- The infinitesimal left action in the tangent coordinates of the orbit. -/
def fundamental (R : P.RealForm K) (X : E) (q : G ⧸ K) : P.lie K :=
  dProject R (rep q) (P.ad (rep q)⁻¹ X)

lemma fundamental_project (R : P.RealForm K) (X : E) (a : G) :
    fundamental R X (project K a) = dProject R a (P.ad a⁻¹ X) := by
  have h := dProject_shift R (project_rep (project K a)) (P.ad a⁻¹ X)
  rw [← P.ad_mul, mul_assoc, mul_inv_cancel, mul_one] at h
  exact h

lemma fundamental_one (R : P.RealForm K) (X : E) :
    fundamental R X (project K 1) = dProject R 1 X := by
  rw [fundamental_project, inv_one, P.ad_one]

lemma fundamental_velocity (R : P.RealForm K) {c : ℝ → G} {X : E}
    (hc : P.Curve c X) (q : G ⧸ K) :
    QuotientVelocity R (fun t => left (c t) q) (fundamental R X q) := by
  refine ⟨rep q, fun t => c t * rep q, P.ad (rep q)⁻¹ X,
    ?_, EventuallyEq.rfl, rfl⟩
  simpa only [inv_inv, mul_assoc] using hc.conj (rep q)⁻¹

/-- Pulling a fundamental field back to the base coset. -/
def pulled (R : P.RealForm K) (X : E) (a : G) : P.lie K :=
  dProject R 1 (P.ad a⁻¹ X)

lemma pull_fundamental (R : P.RealForm K) (X : E) (a : G) :
    dLeft R a⁻¹ (project K a) (fundamental R X (project K a)) =
      pulled R X a := by
  unfold pulled
  rw [fundamental_project, dLeft_project, inv_mul_cancel]

lemma pulled_one (R : P.RealForm K) (X : E) :
    pulled R X 1 = dProject R 1 X := by
  rw [pulled, inv_one, P.ad_one]

private def localConjugation (P : LieChart G E) (p : E × E) : E :=
  P.e ((P.e.symm p.1)⁻¹ * P.e.symm p.2 * P.e.symm p.1)

private lemma localConjugation_smooth (P : LieChart G E) :
    ContDiffAt ℂ ∞ (localConjugation P) (0,0) := by
  let μ : E × E → E := fun p => P.e (P.e.symm p.1 * P.e.symm p.2)
  let r : E → E := fun x => P.e (P.e.symm x)⁻¹
  let u : E × E → E × E := fun p => (r p.1,p.2)
  let v : E × E → E × E := fun p => (μ (u p),p.1)
  have h₁ : ContDiffAt ℂ ∞ (fun p : E × E => p.1) (0,0) := contDiffAt_fst
  have h₂ : ContDiffAt ℂ ∞ (fun p : E × E => p.2) (0,0) := contDiffAt_snd
  have hr : ContDiffAt ℂ ∞ r 0 := P.inversion
  have hr₁ : ContDiffAt ℂ ∞ (r ∘ (fun p : E × E => p.1)) (0,0) := by
    apply ContDiffAt.comp ((0 : E),(0 : E))
    · exact hr
    · exact h₁
  have hu : ContDiffAt ℂ ∞ u (0,0) := hr₁.prodMk h₂
  have hμu : ContDiffAt ℂ ∞ μ (u (0,0)) := by
    simp only [u,r,P.symm_zero,inv_one,P.centre]
    exact P.product
  have hv : ContDiffAt ℂ ∞ v (0,0) :=
    (hμu.comp ((0 : E),(0 : E)) hu).prodMk h₁
  have hμv : ContDiffAt ℂ ∞ μ (v (0,0)) := by
    simp only [v,μ,u,r,P.symm_zero,inv_one,P.centre,mul_one]
    exact P.product
  refine (hμv.comp ((0 : E),(0 : E)) hv).congr_of_eventuallyEq ?_
  have ha : ContinuousAt (fun p : E × E => P.e.symm p.1) (0,0) :=
    Filter.Tendsto.comp (P.e.symm.continuousAt P.zero_mem) h₁.continuousAt
  have hb : ContinuousAt (fun p : E × E => P.e.symm p.2) (0,0) :=
    Filter.Tendsto.comp (P.e.symm.continuousAt P.zero_mem) h₂.continuousAt
  have hi : (P.e.symm 0)⁻¹ ∈ P.e.source := by
    rw [P.symm_zero,inv_one]
    exact P.one_mem
  have hj : (P.e.symm 0)⁻¹ * P.e.symm 0 ∈ P.e.source := by
    rw [inv_mul_cancel]
    exact P.one_mem
  filter_upwards [ha.inv (P.e.open_source.mem_nhds hi),
    (ha.inv.mul hb) (P.e.open_source.mem_nhds hj)] with p hp hq
  change (P.e.symm p.1)⁻¹ ∈ P.e.source at hp
  change (P.e.symm p.1)⁻¹ * P.e.symm p.2 ∈ P.e.source at hq
  simp only [localConjugation,Function.comp_apply,v,μ,u,r,
    P.e.left_inv hp,P.e.left_inv hq]

/-- The inverse adjoint action in a centered group chart. -/
def chartAdInv (P : LieChart G E) (Y x : E) : E :=
  P.ad (P.e.symm x)⁻¹ Y

lemma chartAdInv_smooth (P : LieChart G E) (Y : E) :
    ContDiffAt ℂ ∞ (chartAdInv P Y) 0 := by
  let j : E → E × E := fun x => (x,0)
  have hj : ContDiffAt ℂ ∞ j 0 := contDiffAt_id.prodMk contDiffAt_const
  have hd : ContDiffAt ℂ ∞ (fderiv ℂ (localConjugation P)) (j 0) :=
    (localConjugation_smooth P).fderiv_right (by simp)
  have hz : ContDiffAt ℂ ∞ (fun _ : E => ((0 : E),Y)) 0 := contDiffAt_const
  have h : ContDiffAt ℂ ∞
      (fun x : E => fderiv ℂ (localConjugation P) (x,0) (0,Y)) 0 :=
    (hd.comp (0 : E) hj).clm_apply hz
  refine h.congr_of_eventuallyEq ?_
  have h₁ : ContDiffAt ℂ 1 (localConjugation P) (0,0) :=
    (localConjugation_smooth P).of_le (by simp)
  have hn : ∀ᶠ p in 𝓝 ((0 : E),(0 : E)), ContDiffAt ℂ 1 (localConjugation P) p := by
    apply h₁.eventually <;> simp
  have ht : Tendsto j (𝓝 (0 : E)) (𝓝 ((0 : E),(0 : E))) := hj.continuousAt
  filter_upwards [ht.eventually hn] with x hx
  have hf : HasFDerivAt (localConjugation P)
      (fderiv ℂ (localConjugation P) (x,0)) (x,0) :=
    (hx.differentiableAt (by simp)).hasFDerivAt
  let J : E →L[ℂ] (E × E) := (0 : E →L[ℂ] E).prod (ContinuousLinearMap.id ℂ E)
  have hJ : HasFDerivAt (fun y : E => (x,y)) J 0 := by
    have he : (fun y : E => (x,y)) = fun y => (x,(0 : E)) + J y := by
      funext y
      change (x,y) = (x+0,0+y)
      rw [add_zero,zero_add]
    rw [he]
    have hj' : HasFDerivAt (fun y : E => J y) J 0 := J.hasFDerivAt
    exact hj'.const_add (x,(0 : E))
  have hc := HasFDerivAt.comp (𝕜 := ℂ) (f := fun y : E => (x,y))
    (g := localConjugation P) (0 : E) hf hJ
  rw [chartAdInv,LieChart.ad,inv_inv]
  exact DFunLike.congr_fun hc.fderiv Y

private lemma adjoint_speed {c : ℝ → G} {U : E} (hc : P.Curve c U) (Y : E) :
    HasDerivAt (fun t => P.ad (c t)⁻¹ Y) (fderiv ℂ (chartAdInv P Y) 0 U) 0 := by
  have h : HasFDerivAt (chartAdInv P Y)
      ((fderiv ℂ (chartAdInv P Y) 0).restrictScalars ℝ) (P.e (c 0)) := by
    rw [hc.start,P.centre]
    exact ((chartAdInv_smooth P Y).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  refine (h.comp_hasDerivAt 0 hc.speed).congr_of_eventuallyEq ?_
  filter_upwards [hc.inverse_chart] with t ht
  simp only [Function.comp_apply,chartAdInv,ht]

private lemma adjoint_imaginary (P : LieChart G E) (Y U : E) :
    fderiv ℂ (chartAdInv P (Complex.I • Y)) 0 U =
      Complex.I • fderiv ℂ (chartAdInv P Y) 0 U := by
  let J : E →L[ℂ] E := Complex.I • ContinuousLinearMap.id ℂ E
  have he : chartAdInv P (Complex.I • Y) = J ∘ chartAdInv P Y := by
    funext x
    exact map_smul (P.ad (P.e.symm x)⁻¹) Complex.I Y
  rw [he]
  have h := HasFDerivAt.comp (𝕜 := ℂ) (f := chartAdInv P Y) (g := ⇑J) (0 : E)
    J.hasFDerivAt ((chartAdInv_smooth P Y).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun h.fderiv U

private def asCLM {V : Type*} {W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V →ₗ[ℝ] W) : V →L[ℝ] W :=
  ⟨f,f.continuous_of_finiteDimensional⟩

private def asBilinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  asCLM (show V →ₗ[ℝ] V →L[ℝ] ℝ from
    { toFun := fun x => asCLM (b x)
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        exact DFunLike.congr_fun (map_add b x y) z
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro z
        exact DFunLike.congr_fun (map_smul b r x) z })

variable [FiniteDimensional ℝ E]

/-- The bracket is the derivative of the field pulled back by the flow.
The following two lemmas verify this description on the actual quotient. -/
def bracketAtOrigin (R : P.RealForm K) (U Y : E) : P.lie K :=
  dProject R 1 (fderiv ℂ (chartAdInv P Y) 0 U)

lemma pulled_speed (R : P.RealForm K) {c : ℝ → G} {U : E}
    (hc : P.Curve c U) (Y : E) :
    HasDerivAt (fun t => pulled R Y (c t)) (bracketAtOrigin R U Y) 0 := by
  let Q := asCLM (dProject R 1)
  exact Q.hasFDerivAt.comp_hasDerivAt 0 (adjoint_speed hc Y)

lemma bracket_flow (R : P.RealForm K) (L : P.Exponential) (U Y : E) :
    HasDerivAt (fun t : ℝ =>
      dLeft R (L.exp (t • U))⁻¹ (left (L.exp (t • U)) (project K 1))
        (fundamental R Y (left (L.exp (t • U)) (project K 1))))
      (bracketAtOrigin R U Y) 0 := by
  simp only [left_project,mul_one,pull_fundamental]
  exact pulled_speed R (L.tangent U) Y

private lemma bracket_real (R : P.RealForm K) (u v : P.lie K) :
    bracketAtOrigin R (u : E) (v : E) = 0 := by
  obtain ⟨c,hc,hk⟩ := u.property
  refine (pulled_speed R hc (v : E)).unique ?_
  have hz : HasDerivAt (fun _ : ℝ => (0 : P.lie K)) 0 0 := hasDerivAt_const _ _
  refine hz.congr_of_eventuallyEq ?_
  filter_upwards [hk] with t ht
  change dProject R 1 (P.ad (c t)⁻¹ (v : E)) = 0
  exact (dProject_zero R 1 _).mpr ((P.ad_mem (K.inv_mem ht) _).mpr v.property)

/-- Complex linearity in both arguments changes the sign of the real-real
variation. Its projection therefore still vanishes. -/
lemma bracket_axis (R : P.RealForm K) (u v : P.lie K) :
    bracketAtOrigin R (P.axisMap K u) (P.axisMap K v) = 0 := by
  change dProject R 1 (fderiv ℂ (chartAdInv P (Complex.I • (v : E))) 0
    (Complex.I • (u : E))) = 0
  rw [adjoint_imaginary, map_smul (fderiv ℂ (chartAdInv P (v : E)) 0)
    Complex.I (u : E), smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  change -bracketAtOrigin R (u : E) (v : E) = 0
  rw [bracket_real,neg_zero]

lemma imaginaryFirstVariation (R : P.RealForm K) (u v : P.lie K)
    {c : ℝ → G} (hc : P.Curve c (P.axisMap K u)) :
    HasDerivAt (fun t => dProject R 1 (P.ad (c t)⁻¹ (P.axisMap K v))) 0 0 := by
  have h := pulled_speed R hc (P.axisMap K v)
  rw [bracket_axis] at h
  exact h

abbrev MetricTensor (P : LieChart G E) (K : Subgroup G) :=
  (G ⧸ K) → P.lie K →ₗ[ℝ] P.lie K →ₗ[ℝ] ℝ

def IsInvariant (R : P.RealForm K) (m : MetricTensor P K) : Prop :=
  ∀ (b : G) (q : G ⧸ K) (v w : P.lie K),
    m (left b q) (dLeft R b q v) (dLeft R b q w) = m q v w

def pairing (R : P.RealForm K) (m : MetricTensor P K) (X Y : E) (q : G ⧸ K) : ℝ :=
  m q (fundamental R X q) (fundamental R Y q)

lemma pairing_translated (R : P.RealForm K) (m : MetricTensor P K)
    (hi : IsInvariant R m) (X Y : E) (a : G) :
    pairing R m X Y (project K a) =
      m (project K 1) (pulled R X a) (pulled R Y a) := by
  have h := hi a⁻¹ (project K a) (fundamental R X (project K a))
    (fundamental R Y (project K a))
  rw [left_project,inv_mul_cancel,pull_fundamental,pull_fundamental] at h
  exact h.symm

private lemma pulled_diff (R : P.RealForm K) (X : E) :
    DifferentiableAt ℝ (fun z : E => pulled R X (P.e.symm z)) 0 := by
  let Q := asCLM (dProject R 1)
  have h : DifferentiableAt ℝ (chartAdInv P X) 0 :=
    (((chartAdInv_smooth P X).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).differentiableAt
  exact (HasFDerivAt.comp (𝕜 := ℝ) (f := chartAdInv P X) (g := ⇑Q)
    (0 : E) Q.hasFDerivAt h.hasFDerivAt).differentiableAt

lemma pairing_diff (R : P.RealForm K) (m : MetricTensor P K)
    (hi : IsInvariant R m) (X Y : E) :
    DifferentiableAt ℝ (fun z : E => pairing R m X Y (project K (P.e.symm z))) 0 := by
  let B := asBilinear (m (project K 1))
  have hX : DifferentiableAt ℝ (fun z : E => B (pulled R X (P.e.symm z))) 0 :=
    B.hasFDerivAt.differentiableAt.comp (0 : E) (pulled_diff R X)
  have he : (fun z : E => pairing R m X Y (project K (P.e.symm z))) =
      fun z : E => B (pulled R X (P.e.symm z)) (pulled R Y (P.e.symm z)) := by
    funext z
    exact pairing_translated R m hi X Y (P.e.symm z)
  rw [he]
  exact hX.clm_apply (pulled_diff R Y)

private lemma bilinear_speed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {u v : ℝ → V} {x y : V}
    (hu : HasDerivAt u x 0) (hv : HasDerivAt v y 0) :
    HasDerivAt (fun t => B (u t) (v t)) (B x (v 0) + B (u 0) y) 0 := by
  have h : HasDerivAt (fun t => B (u t)) (B x) 0 :=
    B.hasFDerivAt.comp_hasDerivAt 0 hu
  first
  | simpa only [add_comm] using h.clm_apply hv
  | have hL : HasFDerivAt (fun t => B (u t))
        (ContinuousLinearMap.toSpanSingleton ℝ (B x)) (0 : ℝ) := h
    have hR : HasFDerivAt v (ContinuousLinearMap.toSpanSingleton ℝ y) (0 : ℝ) := hv
    simpa [add_comm] using (hL.clm_apply hR).hasDerivAt

/-- Differential in the identity chart of the scalar pairing on the quotient. -/
def pairingRate (R : P.RealForm K) (m : MetricTensor P K) (X Y : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun z : E => pairing R m X Y (project K (P.e.symm z))) 0

/-- Differentiating the isometry identity gives the Killing equation on
fundamental test fields. -/
lemma killingEquation (R : P.RealForm K) (m : MetricTensor P K)
    (hi : IsInvariant R m) (U X Y : E) :
    pairingRate R m X Y U =
      m (project K 1) (bracketAtOrigin R U X) (fundamental R Y (project K 1)) +
      m (project K 1) (fundamental R X (project K 1)) (bracketAtOrigin R U Y) := by
  let c : ℝ → G := fun t => P.e.symm (t • U)
  have hc : P.Curve c U := P.line U
  have hd : HasDerivAt (fun t => pairing R m X Y (project K (c t)))
      (pairingRate R m X Y U) 0 :=
    hc.chain (fun a => pairing R m X Y (project K a)) (pairing_diff R m hi X Y)
  have h := bilinear_speed (asBilinear (m (project K 1)))
    (pulled_speed R hc X) (pulled_speed R hc Y)
  simp only [hc.start,pulled_one] at h
  rw [fundamental_one,fundamental_one]
  refine hd.unique (h.congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun t => pairing_translated R m hi X Y (c t)

private lemma rate_vertical (R : P.RealForm K) (m : MetricTensor P K)
    (hi : IsInvariant R m) (X Y : E) (u : P.lie K) :
    pairingRate R m X Y (u : E) = 0 := by
  obtain ⟨c,hc,hk⟩ := u.property
  have h := hc.chain (fun a => pairing R m X Y (project K a)) (pairing_diff R m hi X Y)
  refine h.unique ?_
  have h₀ : HasDerivAt (fun _ : ℝ => pairing R m X Y (project K 1)) 0 0 :=
    hasDerivAt_const _ _
  refine h₀.congr_of_eventuallyEq ?_
  filter_upwards [hk] with t ht
  have he : project K 1 = project K (c t) := by
    apply (project_eq K _ _).mpr
    rw [inv_one,one_mul]
    exact ht
  exact congrArg (pairing R m X Y) he.symm

/-- The real-form splitting accounts for every direction of the group chart.
The real component is vertical and the imaginary component has zero variation. -/
lemma pairingRate_axis_zero (R : P.RealForm K) (m : MetricTensor P K)
    (hi : IsInvariant R m) (u v : P.lie K) :
    pairingRate R m (P.axisMap K u) (P.axisMap K v) = 0 := by
  apply ContinuousLinearMap.ext
  intro Z
  obtain ⟨⟨a,b⟩,h,_⟩ := R.2 Z
  change Z = (a : E) + P.axisMap K b at h
  change pairingRate R m (P.axisMap K u) (P.axisMap K v) Z = 0
  rw [h,map_add,rate_vertical R m hi _ _ a,killingEquation R m hi (P.axisMap K b)]
  simp [bracket_axis]

lemma pairing_stationary (R : P.RealForm K) (m : MetricTensor P K)
    (hi : IsInvariant R m) (u v : P.lie K) :
    HasFDerivAt (fun z : E => pairing R m (P.axisMap K u) (P.axisMap K v)
      (project K (P.e.symm z))) (0 : E →L[ℝ] ℝ) 0 := by
  rw [← pairingRate_axis_zero R m hi u v]
  exact (pairing_diff R m hi _ _).hasFDerivAt

lemma pairing_quotient_stationary (R : P.RealForm K) (m : MetricTensor P K)
    (hi : IsInvariant R m) (u v : P.lie K) {p : ℝ → G ⧸ K} {w : P.lie K}
    (hp : p 0 = project K 1) (hv : QuotientVelocity R p w) :
    HasDerivAt (fun t => pairing R m (P.axisMap K u) (P.axisMap K v) (p t)) 0 0 := by
  obtain ⟨c,Z,hc,he,_⟩ := recenter hv (1 : G) hp.symm
  have h : HasDerivAt (fun t => pairing R m (P.axisMap K u) (P.axisMap K v)
      (project K (c t))) (pairingRate R m (P.axisMap K u) (P.axisMap K v) Z) 0 :=
    hc.chain (fun a => pairing R m (P.axisMap K u) (P.axisMap K v) (project K a))
      (pairing_diff R m hi _ _)
  rw [pairingRate_axis_zero R m hi u v] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [he] with t ht
  simp only [ht,one_mul]

/-- The metric dual of a tangent vector, evaluated on all fundamental fields. -/
def lowerAtOrigin (R : P.RealForm K) (m : MetricTensor P K)
    (a : P.lie K) (Z : E) : ℝ :=
  m (project K 1) a (fundamental R Z (project K 1))

lemma lower_injective (R : P.RealForm K) (m : MetricTensor P K)
    (hp : ∀ v : P.lie K, v ≠ 0 → 0 < m (project K 1) v v) :
    Function.Injective (lowerAtOrigin R m) := by
  intro u v h
  by_contra hn
  obtain ⟨Z,hZ⟩ := dProject_surjective R (1 : G) (u-v)
  have he := congrFun h Z
  change m (project K 1) u (fundamental R Z (project K 1)) =
    m (project K 1) v (fundamental R Z (project K 1)) at he
  rw [fundamental_one,hZ] at he
  have hs : m (project K 1) (u-v) (u-v) =
      m (project K 1) u (u-v) - m (project K 1) v (u-v) :=
    DFunLike.congr_fun (map_sub (m (project K 1)) u v) (u-v)
  rw [he,sub_self] at hs
  exact (ne_of_gt (hp (u-v) (sub_ne_zero.mpr hn))) hs

/-- The Koszul formula with its first two fields both equal to X♯, divided
by two. The last argument is the generator of the test field. -/
def koszulAcceleration (R : P.RealForm K) (m : MetricTensor P K) (X Z : E) : ℝ :=
  pairingRate R m X Z X -
    m (project K 1) (fundamental R X (project K 1)) (bracketAtOrigin R X Z) -
    pairingRate R m X X Z / 2

/-- Raising the Koszul covector at the origin. The representation identity
and injectivity below verify that this inverse is taken on its range and
that the representing tangent vector is unique. -/
def leviCivitaAcceleration (R : P.RealForm K) (m : MetricTensor P K)
    (X : E) : P.lie K :=
  Function.invFun (lowerAtOrigin R m) (koszulAcceleration R m X)

lemma koszul_killing (R : P.RealForm K) (m : MetricTensor P K)
    (hi : IsInvariant R m) (u : P.lie K) (Z : E) :
    koszulAcceleration R m (P.axisMap K u) Z =
      -(pairingRate R m (P.axisMap K u) (P.axisMap K u) Z / 2) := by
  unfold koszulAcceleration
  rw [killingEquation R m hi (P.axisMap K u) (P.axisMap K u) Z,
    bracket_axis R u u]
  simp

lemma acceleration_zero (R : P.RealForm K) (m : MetricTensor P K)
    (hi : IsInvariant R m)
    (hp : ∀ v : P.lie K, v ≠ 0 → 0 < m (project K 1) v v) (u : P.lie K) :
    lowerAtOrigin R m (leviCivitaAcceleration R m (P.axisMap K u)) =
      koszulAcceleration R m (P.axisMap K u) ∧
    leviCivitaAcceleration R m (P.axisMap K u) = 0 := by
  have hz : lowerAtOrigin R m 0 = koszulAcceleration R m (P.axisMap K u) := by
    funext Z
    rw [koszul_killing R m hi u Z,pairingRate_axis_zero R m hi u u]
    simp [lowerAtOrigin]
  have hex : ∃ a, lowerAtOrigin R m a = koszulAcceleration R m (P.axisMap K u) :=
    ⟨0,hz⟩
  have hrep : lowerAtOrigin R m (leviCivitaAcceleration R m (P.axisMap K u)) =
      koszulAcceleration R m (P.axisMap K u) := Function.invFun_eq hex
  exact ⟨hrep,lower_injective R m hp (hrep.trans hz.symm)⟩

end KillingAtOrigin

open KillingAtOrigin
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

/-- For X = iξ the squared norm of the fundamental field has zero differential
at eK and its Levi-Civita acceleration vanishes there. The differential is
also stated on every quotient velocity, independently of the chosen lift. -/
theorem mabuchiKillingAccelerationAtOrigin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]
    (P : LieChart G E) (A : HolAction P n Y)
    {η : Forms n Y} (ωY : MabuchiSpace η)
    (R : P.RealForm (A.stabilizer ωY.val)) (M : MomentMap A ωY.val) :
    let K := A.stabilizer ωY.val
    let m := M.metric R ωY.property
    ∀ ξ : P.lie K,
      let X := P.axisMap K ξ
      let F := fundamental R X
      let sq := fun q : G ⧸ K => m q (F q) (F q)
      (∀ (L : P.Exponential) (q : G ⧸ K),
        QuotientVelocity R (fun t : ℝ => left (L.exp (t • X)) q) (F q)) ∧
      HasFDerivAt (fun z : E => sq (project K (P.e.symm z))) (0 : E →L[ℝ] ℝ) 0 ∧
      (∀ (p : ℝ → G ⧸ K) (v : P.lie K), p 0 = project K 1 →
        QuotientVelocity R p v → HasDerivAt (fun t => sq (p t)) 0 0) ∧
      lowerAtOrigin R m (leviCivitaAcceleration R m X) = koszulAcceleration R m X ∧
      leviCivitaAcceleration R m X = 0 := by
  dsimp only
  intro ξ
  let m := M.metric R ωY.property
  have hi : IsInvariant R m := M.metric_invariant R ωY.property
  refine ⟨?_,pairing_stationary R m hi ξ ξ,?_,?_⟩
  · intro L q
    exact fundamental_velocity R (L.tangent (P.axisMap (A.stabilizer ωY.val) ξ)) q
  · intro p v hp hv
    exact pairing_quotient_stationary R m hi ξ ξ hp hv
  · exact acceleration_zero R m hi
      (M.metric_positive R ωY.property (project (A.stabilizer ωY.val) 1)) ξ

end ComplexFiberBundle.Geometry.Mabuchi
end
