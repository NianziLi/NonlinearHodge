import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteOrbitDifferentialTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-
Li–Sheng, Holomorphic connections, Corollary 3.2, source line 1106.
This is the local product-coordinate argument for the kernel of the
action. The finite orbit differential is supplied by `FiniteOrbitDifferentialTest`.

All derivatives below are complex derivatives in the centered charts of
OrbitTest. Products of finite function spaces use the supremum norm, so
the balls in the two factors are polydiscs, including in dimension zero.
The subgroup is described by ambient holomorphic slice charts, with the
restricted chart changes, multiplication and inversion checked in those
charts. Its tangent space is computed using velocities of actual curves.
-/

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace NzLean.HolomorphicConnections
open OrbitTest

namespace CosetChart

section Algebra

variable (G Y : Type*) [Group G] [MulAction G Y]

def ineffective : Subgroup G where
  carrier := {g | ∀ y : Y, g • y = y}
  one_mem' := by
    intro y
    exact one_smul G y
  mul_mem' := by
    intro a b ha hb y
    change ∀ z : Y, a • z = z at ha
    change ∀ z : Y, b • z = z at hb
    rw [mul_smul, hb y, ha y]
  inv_mem' := by
    intro a ha y
    change ∀ z : Y, a • z = z at ha
    have h := inv_smul_smul a y
    rw [ha y] at h
    exact h

private theorem ineffective_normal : (ineffective G Y).Normal := by
  constructor
  intro n hn g
  change ∀ y : Y, n • y = y at hn
  change ∀ y : Y, (g * n * g⁻¹) • y = y
  intro y
  rw [mul_smul, mul_smul, hn, smul_inv_smul]

end Algebra

/-- The left coset gN, expressed by its membership criterion. -/
def leftCoset {G : Type*} [Group G] (N : Subgroup G) (g : G) : Set G :=
  {x | g⁻¹ * x ∈ N}

private theorem coset_orbits (G Y : Type*) [Group G] [MulAction G Y]
    (g h : G) :
    leftCoset (ineffective G Y) g = leftCoset (ineffective G Y) h ↔
      ∀ y : Y, g • y = h • y := by
  have hm (a b : G) : b ∈ leftCoset (ineffective G Y) a ↔
      ∀ y : Y, b • y = a • y := by
    change (∀ y : Y, (a⁻¹ * b) • y = y) ↔ _
    constructor
    · intro hb y
      have e := hb y
      rw [mul_smul] at e
      exact (smul_inv_smul a (b • y)).symm.trans
        (congrArg (fun z : Y => a • z) e)
    · intro hb y
      rw [mul_smul, hb y, inv_smul_smul]
  constructor
  · intro he
    have hg : g ∈ leftCoset (ineffective G Y) g :=
      (hm g g).mpr (fun _ => rfl)
    rw [he] at hg
    exact (hm h g).mp hg
  · intro he
    apply Set.ext
    intro x
    rw [hm, hm]
    exact ⟨fun hx y => (hx y).trans (he y),
      fun hx y => (hx y).trans (he y).symm⟩

section Coordinates

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- Pointwise holomorphy of a parametrization with values in a manifold. -/
def InChart (q : P → X) (p : P) : Prop :=
  ContinuousAt q p ∧ DifferentiableAt ℂ (coord E (q p) ∘ q) p

/-- A biholomorphism between the specified open sets, in centered charts.
The functions are total representatives of the two mutually inverse maps. -/
structure BiChart (W : Set X) (D : Set P) (c : X → P) (j : P → X) : Prop where
  openW : IsOpen W
  openD : IsOpen D
  maps : ∀ x ∈ W, c x ∈ D
  mapsInv : ∀ p ∈ D, j p ∈ W
  left : ∀ x ∈ W, j (c x) = x
  right : ∀ p ∈ D, c (j p) = p
  ct : ∀ x ∈ W, ContinuousAt c x
  forward : ∀ x ∈ W, DifferentiableAt ℂ (c ∘ uncoord E x) 0
  back : ∀ p ∈ D, InChart E j p

omit [NormedSpace ℂ E] in
private theorem coord_tends (x : X) :
    Tendsto (coord E x) (𝓝 x) (𝓝 0) := by
  have hc : ContinuousAt (coord E x) x :=
    ((chartAt E x).continuousAt (mem_chart_source E x)).sub
      (show ContinuousAt (fun _ : X => chartAt E x x) x from continuousAt_const)
  have h := hc.tendsto
  rw [show coord E x x = 0 from sub_self _] at h
  exact h

private theorem continuous_of_forward {c : X → P} {x : X}
    (h : DifferentiableAt ℂ (c ∘ uncoord E x) 0) : ContinuousAt c x := by
  have ht := h.continuousAt.tendsto.comp (coord_tends E x)
  rw [Function.comp_apply, uncoord_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  simp only [Function.comp_apply, uncoord_coord E x hy]

private theorem uncoord_hol (x : X) : InChart E (uncoord E x) 0 := by
  constructor
  · unfold ContinuousAt
    rw [uncoord_zero]
    exact uncoord_tendsto E x
  · rw [uncoord_zero]
    exact ((hasFDerivAt_id (𝕜 := ℂ) (0 : E)).congr_of_eventuallyEq
      (coord_uncoord E x)).differentiableAt

/-- Chain rule with an intermediate manifold chart. -/
private theorem chain {q : P → X} {k : X → Q} {p : P} {x : X}
    (hx : q p = x) (cq : ContinuousAt q p)
    (dq : DifferentiableAt ℂ (coord E x ∘ q) p)
    (dk : DifferentiableAt ℂ (k ∘ uncoord E x) 0) :
    HasFDerivAt (k ∘ q)
      ((fderiv ℂ (k ∘ uncoord E x) 0).comp
        (fderiv ℂ (coord E x ∘ q) p)) p := by
  have h0 : (coord E x ∘ q) p = 0 := by
    rw [Function.comp_apply, hx]
    exact sub_self _
  have d : HasFDerivAt (k ∘ uncoord E x)
      (fderiv ℂ (k ∘ uncoord E x) 0) ((coord E x ∘ q) p) := by
    rw [h0]
    exact dk.hasFDerivAt
  have hm : q p ∈ (chartAt E x).source := by
    rw [hx]
    exact mem_chart_source E x
  have he : ∀ᶠ z in 𝓝 p, q z ∈ (chartAt E x).source :=
    cq ((chartAt E x).open_source.mem_nhds hm)
  refine (d.comp p dq.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  simp only [Function.comp_apply, uncoord_coord E x hz]

private theorem transition [IsManifold 𝓘(ℂ, E) 1 X]
    {a b : X} {v : E}
    (ht : v + chartAt E b b ∈ (chartAt E b).target)
    (hs : uncoord E b v ∈ (chartAt E a).source) :
    DifferentiableAt ℂ (coord E a ∘ uncoord E b) v := by
  have hi : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E)
      (chartAt E b).symm (v + chartAt E b b) :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, E)) (chart_mem_atlas E b) ht
  have ho : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E a)
      ((chartAt E b).symm (v + chartAt E b b)) :=
    mdifferentiableAt_atlas (I := 𝓘(ℂ, E)) (chart_mem_atlas E a) hs
  have d : DifferentiableAt ℂ ((chartAt E a) ∘ (chartAt E b).symm)
      (v + chartAt E b b) := by
    first
    | exact mdifferentiableAt_iff_differentiableAt.mp (ho.comp _ hi)
    | exact (ho.comp _ hi).differentiableAt
  have ds : DifferentiableAt ℂ (fun u : E => u + chartAt E b b) v := by fun_prop
  exact (d.comp v ds).sub_const (chartAt E a a)

private theorem transition_zero [IsManifold 𝓘(ℂ, E) 1 X]
    {a b : X} (h : b ∈ (chartAt E a).source) :
    DifferentiableAt ℂ (coord E a ∘ uncoord E b) 0 := by
  apply transition E
  · rw [zero_add]
    exact (chartAt E b).map_source (mem_chart_source E b)
  · rw [uncoord_zero]
    exact h

variable {E}

private theorem InChart.post {q : P → X} {p : P} (hq : InChart E q p)
    {k : X → Q} (hk : DifferentiableAt ℂ (k ∘ uncoord E (q p)) 0) :
    DifferentiableAt ℂ (k ∘ q) p :=
  (chain E (q := q) (k := k) rfl hq.1 hq.2 hk).differentiableAt

private theorem InChart.precomp {q : P → X} {w : Q → P} {p : Q}
    (hq : InChart E q (w p)) (dw : DifferentiableAt ℂ w p) :
    InChart E (q ∘ w) p := by
  have ct := hq.1.comp dw.continuousAt
  have dt := hq.2.comp p dw
  exact ⟨ct, dt⟩

private theorem InChart.after {q : P → X} {p : P} (hq : InChart E q p)
    {k : X → X} (hk : ChartDiff E E k) : InChart E (k ∘ q) p := by
  refine ⟨hk.1.continuousAt.comp hq.1, ?_⟩
  exact hq.post (k := coord E (k (q p)) ∘ k) (hk.2 (q p))

private theorem InChart.coordD [IsManifold 𝓘(ℂ, E) 1 X]
    {q : P → X} {p : P} (hq : InChart E q p)
    {a : X} (ha : q p ∈ (chartAt E a).source) :
    HasFDerivAt (coord E a ∘ q)
      ((fderiv ℂ (coord E a ∘ uncoord E (q p)) 0).comp
        (fderiv ℂ (coord E (q p) ∘ q) p)) p :=
  chain E (q := q) (k := coord E a) rfl hq.1 hq.2 (transition_zero E ha)

end Coordinates

section LinearAlgebra

variable {E F A B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

private theorem retract_subspace (S : Submodule ℂ E) :
    ∃ p : E →ₗ[ℂ] S, ∀ x : S, p x.val = x := by
  classical
  have hi : Function.Injective S.subtype := fun _ _ h => Subtype.ext h
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective S.subtype
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨p, ?_⟩
  intro x
  first
  | exact DFunLike.congr_fun hp x
  | exact hp x

/-- Choose independent linear combinations of the components of T and
complete them by coordinates on its kernel. -/
private theorem complete_rows (T : E →ₗ[ℂ] F)
    (hr : Module.finrank ℂ T.range = Module.finrank ℂ A)
    (hk : Module.finrank ℂ T.ker = Module.finrank ℂ B) :
    ∃ (L : F →L[ℂ] A) (M : E →L[ℂ] B) (J : E ≃L[ℂ] A × B),
      ∀ x : E, J x = (L (T x), M x) := by
  classical
  let a : T.range ≃ₗ[ℂ] A := LinearEquiv.ofFinrankEq _ _ hr
  let b : T.ker ≃ₗ[ℂ] B := LinearEquiv.ofFinrankEq _ _ hk
  obtain ⟨p, hp⟩ := retract_subspace T.range
  obtain ⟨q, hq⟩ := retract_subspace T.ker
  let L : F →L[ℂ] A := (a.toLinearMap.comp p).toContinuousLinearMap
  let M : E →L[ℂ] B := (b.toLinearMap.comp q).toContinuousLinearMap
  have hL (z : T.range) : L z.val = a z := by
    change a (p z.val) = a z
    rw [hp]
  have hM (z : T.ker) : M z.val = b z := by
    change b (q z.val) = b z
    rw [hq]
  let D : E →ₗ[ℂ] A × B := (L.toLinearMap.comp T).prod M.toLinearMap
  have hinj : Function.Injective D := by
    have hz (x : E) (hx : D x = 0) : x = 0 := by
      have hx₁ : L (T x) = 0 := congrArg Prod.fst hx
      have hx₂ : M x = 0 := congrArg Prod.snd hx
      let z : T.range := ⟨T x, x, rfl⟩
      have ez : z = 0 := a.injective
        ((hL z).symm.trans (hx₁.trans (map_zero a).symm))
      have hxk : T x = 0 := congrArg Subtype.val ez
      let w : T.ker := ⟨x, hxk⟩
      have ew : w = 0 := b.injective
        ((hM w).symm.trans (hx₂.trans (map_zero b).symm))
      exact congrArg Subtype.val ew
    intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, hxy, sub_self]
  have hsur : Function.Surjective D := by
    rintro ⟨u, v⟩
    obtain ⟨x, hx⟩ := (a.symm u).property
    let z : T.ker := b.symm (v - M x)
    have ht : T z.val = 0 := z.property
    refine ⟨x + z.val, Prod.ext ?_ ?_⟩
    · change L (T (x + z.val)) = u
      rw [map_add, ht, add_zero, hx, hL, a.apply_symm_apply]
    · change M (x + z.val) = v
      rw [map_add, hM z]
      change M x + b (b.symm (v - M x)) = v
      rw [b.apply_symm_apply, add_comm, sub_add_cancel]
  exact ⟨L, M, (LinearEquiv.ofBijective D ⟨hinj, hsur⟩).toContinuousLinearEquiv,
    fun _ => rfl⟩

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ A] in
private theorem kernel_by_rank {T : E →ₗ[ℂ] F} {L : E →ₗ[ℂ] A}
    (h : T.ker ≤ L.ker) (hs : Function.Surjective L)
    (hr : Module.finrank ℂ T.range = Module.finrank ℂ A) :
    L.ker = T.ker := by
  have a := LinearMap.finrank_range_add_finrank_ker T
  have b := LinearMap.finrank_range_add_finrank_ker L
  have hl : Module.finrank ℂ L.range = Module.finrank ℂ A := by
    rw [LinearMap.range_eq_top.mpr hs]
    simp
  rw [hr] at a
  rw [hl] at b
  have he : Module.finrank ℂ L.ker = Module.finrank ℂ T.ker :=
    Nat.add_left_cancel (b.trans a.symm)
  exact (Submodule.eq_of_le_of_finrank_le h (le_of_eq he)).symm

end LinearAlgebra

section Inversion

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AssociatedHiggs

variable {E P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]

/-- The holomorphic inverse function theorem, with the two inverse identities
and holomorphy of the inverse on a neighborhood of zero. -/
private theorem inverse_zero {F : E → P} {J : E ≃L[ℂ] P}
    (h0 : F 0 = 0)
    (hd : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ F x)
    (hj : HasFDerivAt F (J : E →L[ℂ] P) 0) :
    ∃ k : P → E, k 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), k (F x) = x) ∧
      ∀ᶠ p in 𝓝 (0 : P), F (k p) = p ∧ DifferentiableAt ℂ k p := by
  let _ := FiniteDimensional.completeSpace ℂ E
  let _ := FiniteDimensional.completeSpace ℂ P
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp hd
  have hdiff : DifferentiableOn ℂ F U := fun x hx =>
    (show DifferentiableAt ℂ F x from hU hx).differentiableWithinAt
  have hc : ContDiffAt ℂ ⊤ F 0 :=
    ((MultiComplexRegularity.differentiableOn_analyticOnNhd ho hdiff).contDiffOn
      ho.uniqueDiffOn).contDiffAt (ho.mem_nhds hu)
  have hc1 : ContDiffAt ℂ 1 F 0 := hc.of_le le_top
  have hs : HasStrictFDerivAt F (J : E →L[ℂ] P) 0 :=
    hc1.hasStrictFDerivAt hj one_ne_zero
  let k := hs.localInverse F J 0
  have hi : ContDiffAt ℂ 1 k (F 0) :=
    hc1.to_localInverse hj one_ne_zero
  have hinv : (∀ᶠ x in 𝓝 (0 : E), k (F x) = x) ∧
      (∀ᶠ p in 𝓝 (F 0), F (k p) = p) := by
    first
    | exact ⟨hs.eventually_left_inverse, hs.eventually_right_inverse⟩
    | let e := hs.toOpenPartialHomeomorph F J 0
      have hm : (0 : E) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
      have hn : F 0 ∈ e.target := e.map_source hm
      constructor
      · filter_upwards [e.open_source.mem_nhds hm] with x hx
        exact e.left_inv hx
      · filter_upwards [e.open_target.mem_nhds hn] with y hy
        exact e.right_inv hy
  have hn : ∀ᶠ p in 𝓝 (F 0), ContDiffAt ℂ 1 k p := by
    first | exact hi.eventually (by simp) | exact hi.eventually
  have hk : ∀ᶠ p in 𝓝 (F 0), F (k p) = p ∧ DifferentiableAt ℂ k p :=
    hinv.2.and (hn.mono fun _ h => h.differentiableAt one_ne_zero)
  refine ⟨k, ?_, hinv.1, ?_⟩
  · simpa only [h0] using hinv.1.self_of_nhds
  · simpa only [h0] using hk

end Inversion

/-- Two centered open polydiscs when the factors are finite function spaces. -/
def polydiscs (A B : Type*) [NormedAddCommGroup A] [NormedAddCommGroup B]
    (t : ℝ) : Set (A × B) :=
  Metric.ball (0 : A) t ×ˢ Metric.ball (0 : B) t

private theorem polydiscs_subset {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B] {t : ℝ}
    {p : A × B} (hp : p ∈ polydiscs A B t) : p ∈ Metric.ball (0 : A × B) t := by
  have ha : ‖p.1‖ < t := by simpa only [Metric.mem_ball, dist_zero_right] using hp.1
  have hb : ‖p.2‖ < t := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2
  rw [Metric.mem_ball, dist_zero_right]
  change max ‖p.1‖ ‖p.2‖ < t
  exact max_lt_iff.mpr ⟨ha, hb⟩

section ProductChart

variable {E A B G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) 1 G]

/-- Shrink both inverse neighborhoods, retaining any prescribed neighborhood
of the identity on the group side. -/
private theorem make_chart {S : Set G} (hS : S ∈ 𝓝 (1 : G))
    (c : G → A × B) (hc : c 1 = 0)
    (hd : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℂ (c ∘ uncoord E (1 : G)) z)
    {J : E ≃L[ℂ] A × B}
    (hj : HasFDerivAt (c ∘ uncoord E (1 : G)) (J : E →L[ℂ] A × B) 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ (W : Set G) (j : A × B → G),
      W ⊆ S ∧ (1 : G) ∈ W ∧ BiChart E W (polydiscs A B t) c j := by
  let F := c ∘ uncoord E (1 : G)
  have hf0 : F 0 = 0 := by simp only [F, Function.comp_apply, uncoord_zero, hc]
  obtain ⟨k, hk0, hkl, hkr⟩ := inverse_zero hf0 hd hj
  let j := uncoord E (1 : G) ∘ k
  have good : ∀ᶠ x in 𝓝 (1 : G), x ∈ S ∧ ContinuousAt c x ∧
      DifferentiableAt ℂ (c ∘ uncoord E x) 0 ∧ j (c x) = x := by
    have htt : ∀ᶠ x in 𝓝 (1 : G), DifferentiableAt ℂ F (coord E 1 x) ∧
        k (F (coord E 1 x)) = coord E 1 x :=
      (coord_tends E (1 : G)).eventually (hd.and hkl)
    filter_upwards [hS, (chartAt E (1 : G)).open_source.mem_nhds
      (mem_chart_source E (1 : G)), htt] with x hx hx' hx''
    have eq : F (coord E 1 x) = c x := congrArg c (uncoord_coord E 1 hx')
    have hu : ∀ᶠ z in 𝓝 (0 : E), uncoord E x z ∈ (chartAt E (1 : G)).source :=
      (uncoord_tendsto E x) ((chartAt E (1 : G)).open_source.mem_nhds hx')
    have d : DifferentiableAt ℂ F ((coord E (1 : G) ∘ uncoord E x) 0) := by
      rw [Function.comp_apply, uncoord_zero]
      exact hx''.1
    have dx : DifferentiableAt ℂ (c ∘ uncoord E x) 0 := by
      refine ((d.comp (0 : E) (transition_zero E hx')).hasFDerivAt.congr_of_eventuallyEq
        ?_).differentiableAt
      filter_upwards [hu] with z hz
      simp only [F, Function.comp_apply, uncoord_coord E 1 hz]
    refine ⟨hx, continuous_of_forward E dx, dx, ?_⟩
    change uncoord E (1 : G) (k (c x)) = x
    rw [← eq, hx''.2, uncoord_coord E 1 hx']
  obtain ⟨O, hO, ho, ho1⟩ := mem_nhds_iff.mp good
  have info {x : G} (hx : x ∈ O) : x ∈ S ∧ ContinuousAt c x ∧
      DifferentiableAt ℂ (c ∘ uncoord E x) 0 ∧ j (c x) = x := hO hx
  have dk : DifferentiableAt ℂ k 0 := hkr.self_of_nhds.2
  have kt : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [hk0] using dk.continuousAt.tendsto
  have jt : Tendsto j (𝓝 0) (𝓝 (1 : G)) := (uncoord_tendsto E (1 : G)).comp kt
  have htgt : ∀ᶠ p in 𝓝 (0 : A × B),
      k p + chartAt E (1 : G) 1 ∈ (chartAt E (1 : G)).target := by
    have ct : ContinuousAt (fun p => k p + chartAt E (1 : G) 1) 0 :=
      dk.continuousAt.add continuousAt_const
    have hm : k 0 + chartAt E (1 : G) 1 ∈ (chartAt E (1 : G)).target := by
      rw [hk0, zero_add]
      exact (chartAt E (1 : G)).map_source (mem_chart_source E (1 : G))
    exact ct ((chartAt E (1 : G)).open_target.mem_nhds hm)
  have goodInv : ∀ᶠ p in 𝓝 (0 : A × B),
      j p ∈ O ∧ c (j p) = p ∧ InChart E j p := by
    have jo : ∀ᶠ p in 𝓝 (0 : A × B), j p ∈ O := jt (ho.mem_nhds ho1)
    filter_upwards [jo, hkr, htgt] with p hp hp' hp''
    let shift : E → E := fun z => z + chartAt E (1 : G) 1
    have cshift : ContinuousAt shift (k p) := by
      unfold shift
      fun_prop
    have cinv : ContinuousAt (chartAt E (1 : G)).symm (shift (k p)) :=
      (chartAt E (1 : G)).symm.continuousAt hp''
    have cu : ContinuousAt (uncoord E (1 : G)) (k p) := by
      have hcomp := cinv.comp cshift
      exact hcomp
    have du : DifferentiableAt ℂ (coord E (j p) ∘ uncoord E (1 : G)) (k p) :=
      transition E hp'' (mem_chart_source E (j p))
    exact ⟨hp, hp'.1, cu.comp hp'.2.continuousAt, du.comp p hp'.2⟩
  obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.mp goodInv
  have invinfo {p : A × B} (hp : p ∈ polydiscs A B t) :
      j p ∈ O ∧ c (j p) = p ∧ InChart E j p := hsub (polydiscs_subset hp)
  have hD : IsOpen (polydiscs A B t) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hd0 : (0 : A × B) ∈ polydiscs A B t :=
    ⟨Metric.mem_ball_self ht, Metric.mem_ball_self ht⟩
  let W := O ∩ c ⁻¹' polydiscs A B t
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact inter_mem (ho.mem_nhds hx.1) ((info hx.1).2.1 (hD.mem_nhds hx.2))
  refine ⟨t, ht, W, j, fun _ hx => (info hx.1).1, ⟨ho1, ?_⟩, ?_⟩
  · change c 1 ∈ polydiscs A B t
    rw [hc]
    exact hd0
  · refine ⟨hw, hD, fun _ hx => hx.2, ?_, fun _ hx => (info hx.1).2.2.2,
      fun _ hp => (invinfo hp).2.1, fun _ hx => (info hx.1).2.1,
      fun _ hx => (info hx.1).2.2.1, fun _ hp => (invinfo hp).2.2⟩
    intro p hp
    refine ⟨(invinfo hp).1, ?_⟩
    change c (j p) ∈ polydiscs A B t
    rw [(invinfo hp).2.1]
    exact hp

end ProductChart

section Differential

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G A B : Type*} [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Differential of the first coordinate, in the preferred chart at g. -/
def du (c : G → A × B) (g : G) : E →ₗ[ℂ] A :=
  (fderiv ℂ ((fun x : G => (c x).1) ∘ uncoord E g) 0).toLinearMap

variable {E} {W : Set G} {D : Set (A × B)} {c : G → A × B} {j : A × B → G}

private theorem rightD (h : BiChart E W D c j) {p : A × B} (hp : p ∈ D)
    (v : A × B) :
    du E c (j p) (fderiv ℂ (coord E (j p) ∘ j) p v) = v.1 := by
  let u := fun x : G => (c x).1
  have d : DifferentiableAt ℂ (u ∘ uncoord E (j p)) 0 :=
    (ContinuousLinearMap.fst ℂ A B).differentiableAt.comp (0 : E)
      (h.forward _ (h.mapsInv _ hp))
  have hj := h.back p hp
  have dc := chain E (q := j) (k := u) rfl hj.1 hj.2 d
  have he : (fun z : A × B => z.1) =ᶠ[𝓝 p] u ∘ j := by
    filter_upwards [h.openD.mem_nhds hp] with z hz
    change z.1 = (c (j z)).1
    rw [h.right z hz]
  have eq := (dc.congr_of_eventuallyEq he).unique
    (ContinuousLinearMap.fst ℂ A B).hasFDerivAt
  exact DFunLike.congr_fun eq v

private theorem du_surjective (h : BiChart E W D c j) (g : G) (hg : g ∈ W) :
    Function.Surjective (du E c g) := by
  have hs (p : A × B) (hp : p ∈ D) : Function.Surjective (du E c (j p)) := by
    intro u
    exact ⟨fderiv ℂ (coord E (j p) ∘ j) p (u, 0), rightD h hp (u, 0)⟩
  have e := hs (c g) (h.maps g hg)
  rw [h.left g hg] at e
  exact e

end Differential

section Detection

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
  {G Y : Type*} [Group G] [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y]

/-- A fixed coordinate representation of the finite orbit map near one. -/
def sample (s : Finset Y) (g : G) (i : ↥s) : V := coord V i.val (g • i.val)

variable {V} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace G] [ChartedSpace E G]

private theorem sample_near
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) (s : Finset Y) :
    ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℂ (sample V s ∘ uncoord E (1 : G)) z := by
  classical
  have hcomp (i : ↥s) : ∀ᶠ z in 𝓝 (0 : E),
      DifferentiableAt ℂ (fun v : E => sample V s (uncoord E (1 : G) v) i) z := by
    obtain ⟨U, ho, h0, hd⟩ := ha.2 1 i.val
    have ct : ContinuousAt (fun z : E => (z, (0 : V))) 0 := by fun_prop
    have hm : ∀ᶠ z in 𝓝 (0 : E), (z, (0 : V)) ∈ U := ct (ho.mem_nhds h0)
    have he : (fun v : E => sample V s (uncoord E (1 : G) v) i) =
        jointCoords E V V (fun (g : G) (y : Y) => g • y) 1 i.val ∘
          (fun v : E => (v, (0 : V))) := by
      funext v
      simp only [sample, Function.comp_apply, jointCoords, uncoord_zero, one_smul]
    filter_upwards [hm] with z hz
    rw [he]
    exact (hd.differentiableAt (ho.mem_nhds hz)).comp z
      (show DifferentiableAt ℂ (fun v : E => (v, (0 : V))) z by fun_prop)
  have hall : ∀ᶠ z in 𝓝 (0 : E), ∀ i : ↥s,
      DifferentiableAt ℂ (fun v : E => sample V s (uncoord E (1 : G) v) i) z :=
    Filter.eventually_all.mpr hcomp
  exact hall.mono fun _ h => differentiableAt_pi.mpr h

omit [NormedSpace ℂ V] [NormedSpace ℂ E] in
private theorem sample_eq_test (s : Finset Y) :
    sample V s ∘ uncoord E (1 : G) = testCoords E V s (1 : G) := by
  funext z i
  change coord V i.val (uncoord E (1 : G) z • i.val) =
    coord V ((1 : G) • i.val) (uncoord E (1 : G) z • i.val)
  rw [one_smul]

variable [IsManifold 𝓘(ℂ, V) 1 Y]
  {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Changing the target charts of the individual orbit maps preserves
annihilation by the common orbit kernel. -/
private theorem sample_kernel
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (s : Finset Y) (L : (↥s → V) →L[ℂ] A) (g : G)
    (hg : ∀ i : ↥s, g • i.val ∈ (chartAt V i.val).source) :
    commonKernel E V G Y g ≤
      LinearMap.ker (fderiv ℂ (L ∘ (sample V s ∘ uncoord E g)) 0).toLinearMap := by
  classical
  let f := sample V s ∘ uncoord E g
  have di (i : ↥s) : DifferentiableAt ℂ (fun z : E => f z i) 0 ∧
      ∀ w : E, w ∈ commonKernel E V G Y g →
        fderiv ℂ (fun z : E => f z i) 0 w = 0 := by
    let q := fun z : E => uncoord E g z • i.val
    have hq : q 0 = g • i.val := by simp only [q, uncoord_zero]
    have dq : InChart V q 0 := by
      constructor
      · unfold ContinuousAt
        rw [hq]
        exact ((firstHolo ha i.val).1.tendsto g).comp (uncoord_tendsto E g)
      · rw [hq]
        exact (firstHolo ha i.val).2 g
    have hm : q 0 ∈ (chartAt V i.val).source := by rw [hq]; exact hg i
    have dc := dq.coordD hm
    rw [hq] at dc
    refine ⟨dc.differentiableAt, ?_⟩
    intro w hw
    change fderiv ℂ (coord V i.val ∘ q) 0 w = 0
    have hz : fderiv ℂ (coord V (g • i.val) ∘ q) 0 w = 0 :=
      (mem_common E V G Y g w).mp hw i.val
    rw [dc.fderiv, ContinuousLinearMap.comp_apply, hz, map_zero]
  have df : DifferentiableAt ℂ f 0 := differentiableAt_pi.mpr (fun i => (di i).1)
  intro w hw
  have hfw : fderiv ℂ f 0 w = 0 := by
    funext i
    let P : (↥s → V) →L[ℂ] V := ContinuousLinearMap.proj i
    have hP : fderiv ℂ (P ∘ f) 0 w = 0 := (di i).2 w hw
    rw [(P.hasFDerivAt.comp (0 : E) df.hasFDerivAt).fderiv] at hP
    exact hP
  change fderiv ℂ (L ∘ f) 0 w = 0
  rw [(L.hasFDerivAt.comp (0 : E) df.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, hfw, map_zero]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
  [IsManifold 𝓘(ℂ, E) 1 G]

private theorem regular_chart
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    (s : Finset Y)
    (hr : Module.finrank ℂ (testD E V s (1 : G)).range = Module.finrank ℂ A)
    (hk : Module.finrank ℂ (testD E V s (1 : G)).ker = Module.finrank ℂ B) :
    ∃ t : ℝ, 0 < t ∧ ∃ (W : Set G) (c : G → A × B) (j : A × B → G),
      (1 : G) ∈ W ∧ c 1 = 0 ∧ BiChart E W (polydiscs A B t) c j ∧
      (∀ g ∈ W, commonKernel E V G Y g ≤ (du E c g).ker) ∧
      ∀ g h : G, (∀ y : Y, g • y = h • y) → (c g).1 = (c h).1 := by
  classical
  obtain ⟨L, M, J, hJ⟩ := complete_rows (testD E V s (1 : G)) hr hk
  let c := fun g : G => (L (sample V s g), M (coord E (1 : G) g))
  let f := sample V s ∘ uncoord E (1 : G)
  let F := fun z : E => (L (f z), M z)
  have h0 : c 1 = 0 := by
    have z : sample V s (1 : G) = 0 := by
      funext i
      change coord V i.val ((1 : G) • i.val) = 0
      rw [one_smul]
      exact sub_self _
    change (L (sample V s (1 : G)), M (coord E (1 : G) 1)) = ((0 : A), (0 : B))
    simp only [z, show coord E (1 : G) 1 = 0 from sub_self _, map_zero]
  have hf : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℂ f z := sample_near ha s
  have dF : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℂ F z :=
    hf.mono fun z hz => (L.differentiableAt.comp z hz).prodMk M.differentiableAt
  have he : c ∘ uncoord E (1 : G) =ᶠ[𝓝 (0 : E)] F := by
    filter_upwards [coord_uncoord E (1 : G)] with z hz
    change (L (f z), M (coord E (1 : G) (uncoord E 1 z))) = (L (f z), M z)
    change coord E (1 : G) (uncoord E 1 z) = z at hz
    rw [hz]
  have dc : ∀ᶠ z in 𝓝 (0 : E), DifferentiableAt ℂ (c ∘ uncoord E (1 : G)) z := by
    obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp he
    filter_upwards [dF, ho.mem_nhds hu] with z hz hz'
    have eq : c ∘ uncoord E (1 : G) =ᶠ[𝓝 z] F :=
      mem_of_superset (ho.mem_nhds hz') hU
    exact (hz.hasFDerivAt.congr_of_eventuallyEq eq).differentiableAt
  have hlinear : (J : E →L[ℂ] A × B) = (L.comp (fderiv ℂ f 0)).prod M := by
    apply ContinuousLinearMap.ext
    intro z
    change J z = (L (fderiv ℂ f 0 z), M z)
    have eq : f = testCoords E V s (1 : G) := sample_eq_test s
    rw [hJ z, eq]
    rfl
  have d0 : HasFDerivAt (c ∘ uncoord E (1 : G)) (J : E →L[ℂ] A × B) 0 := by
    rw [hlinear]
    have d : HasFDerivAt F ((L.comp (fderiv ℂ f 0)).prod M) 0 :=
      (L.hasFDerivAt.comp (0 : E) hf.self_of_nhds.hasFDerivAt).prodMk M.hasFDerivAt
    exact d.congr_of_eventuallyEq he
  let S := {g : G | ∀ i : ↥s, g • i.val ∈ (chartAt V i.val).source}
  have hS : S ∈ 𝓝 (1 : G) := by
    change ∀ᶠ g in 𝓝 (1 : G), ∀ i : ↥s, g • i.val ∈ (chartAt V i.val).source
    apply Filter.eventually_all.mpr
    intro i
    have hm : (1 : G) • i.val ∈ (chartAt V i.val).source := by
      rw [one_smul]
      exact mem_chart_source V i.val
    exact ((firstHolo ha i.val).1.tendsto (1 : G))
      ((chartAt V i.val).open_source.mem_nhds hm)
  obtain ⟨t, ht, W, j, hws, hw1, hchart⟩ := make_chart hS c h0 dc d0
  refine ⟨t, ht, W, c, j, hw1, h0, hchart, ?_, ?_⟩
  · intro g hg
    exact sample_kernel ha s L g (hws hg)
  · intro g h e
    have eq : sample V s g = sample V s h := by
      funext i
      exact congrArg (coord V i.val) (e i.val)
    exact congrArg L eq

end Detection

section Constancy

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The real mean-value inequality applied to the restriction of the
complex derivative. -/
private theorem flat_ball {f : B → V} {a x y : B} {t : ℝ}
    (hd : ∀ z ∈ Metric.ball a t, HasFDerivAt f (0 : B →L[ℂ] V) z)
    (hx : x ∈ Metric.ball a t) (hy : y ∈ Metric.ball a t) : f x = f y := by
  let _ := NormedSpace.restrictScalars ℝ ℂ B
  let _ := NormedSpace.restrictScalars ℝ ℂ V
  let _ : IsScalarTower ℝ ℂ B := by
    constructor
    intro r z v
    change (r • z) • v = (algebraMap ℝ ℂ r) • z • v
    rw [Algebra.smul_def r z, mul_smul]
  let _ : IsScalarTower ℝ ℂ V := by
    constructor
    intro r z v
    change (r • z) • v = (algebraMap ℝ ℂ r) • z • v
    rw [Algebra.smul_def r z, mul_smul]
  have hr : ∀ z ∈ Metric.ball a t, HasFDerivAt f (0 : B →L[ℝ] V) z := by
    intro z hz
    have h := (hd z hz).restrictScalars ℝ
    have e : (0 : B →L[ℂ] V).restrictScalars ℝ = (0 : B →L[ℝ] V) := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [e] at h
    exact h
  have d : ∀ z ∈ Metric.ball a t, DifferentiableAt ℝ f z :=
    fun z hz => (hr z hz).differentiableAt
  have bound : ∀ z ∈ Metric.ball a t, ‖fderiv ℝ f z‖ ≤ (0 : ℝ) := by
    intro z hz
    rw [(hr z hz).fderiv, norm_zero]
  have cv : Convex ℝ (Metric.ball a t) := convex_ball a t
  have h := cv.norm_image_sub_le_of_norm_fderiv_le d bound hx hy
  rw [zero_mul] at h
  have e := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  exact e.symm

private theorem locally_constant_on {X Y : Type*} [TopologicalSpace X]
    {D : Set X} {f : X → Y} (hc : IsPreconnected D)
    (hl : ∀ x ∈ D, ∀ᶠ z in 𝓝 x, f z = f x)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) : f x = f y := by
  classical
  by_contra hne
  let S := {z | f z = f x}
  let T := {z | f z ≠ f x}
  have hs (z : X) (hz : z ∈ D) (he : f z = f x) : z ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr ((hl z hz).mono fun _ e => e.trans he)
  have ht (z : X) (hz : z ∈ D) (he : f z ≠ f x) : z ∈ interior T :=
    mem_interior_iff_mem_nhds.mpr
      ((hl z hz).mono fun _ e h => he (e.symm.trans h))
  have hsub : D ⊆ interior S ∪ interior T := by
    intro z hz
    by_cases he : f z = f x
    · exact Or.inl (hs z hz he)
    · exact Or.inr (ht z hz he)
  obtain ⟨z, _, hzs, hzt⟩ := hc (interior S) (interior T)
    isOpen_interior isOpen_interior hsub ⟨x, hx, hs x hx rfl⟩
      ⟨y, hy, ht y hy (Ne.symm hne)⟩
  have hzt' : f z ≠ f x := interior_subset hzt
  exact hzt' (interior_subset hzs)

private theorem constant_ball (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
    (f : B → Y) {t : ℝ}
    (hd : ∀ z ∈ Metric.ball (0 : B) t, ContinuousAt f z ∧
      HasFDerivAt (coord V (f z) ∘ f) (0 : B →L[ℂ] V) z)
    {x y : B} (hx : x ∈ Metric.ball (0 : B) t) (hy : y ∈ Metric.ball (0 : B) t) :
    f x = f y := by
  let _ := NormedSpace.restrictScalars ℝ ℂ B
  have hc : IsPreconnected (Metric.ball (0 : B) t) := (convex_ball (0 : B) t).isPreconnected
  refine locally_constant_on hc ?_ hx hy
  intro z hz
  have hs : ∀ᶠ w in 𝓝 z, f w ∈ (chartAt V (f z)).source :=
    (hd z hz).1 ((chartAt V (f z)).open_source.mem_nhds (mem_chart_source V (f z)))
  have hn : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (0 : B) t ∧
      f w ∈ (chartAt V (f z)).source :=
    (show ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (0 : B) t from
      Metric.isOpen_ball.mem_nhds hz).and hs
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hn
  have dz (w : B) (hw : w ∈ Metric.ball z δ) :
      HasFDerivAt (coord V (f z) ∘ f) (0 : B →L[ℂ] V) w := by
    have hmem : w ∈ Metric.ball (0 : B) t ∧ f w ∈ (chartAt V (f z)).source := hδs hw
    have df := hd w hmem.1
    have di : InChart V f w := ⟨df.1, df.2.differentiableAt⟩
    have d := di.coordD hmem.2
    rw [df.2.fderiv] at d
    simpa using d
  have hzδ : z ∈ Metric.ball z δ := Metric.mem_ball_self hδ
  filter_upwards [Metric.isOpen_ball.mem_nhds hzδ] with w hw
  have hm : f w ∈ (chartAt V (f z)).source := (hδs hw).2
  have e : coord V (f z) (f w) = coord V (f z) (f z) :=
    flat_ball (f := coord V (f z) ∘ f) (a := z) (x := w) (y := z) (t := δ) dz hw hzδ
  calc
    f w = uncoord V (f z) (coord V (f z) (f w)) := (uncoord_coord V (f z) hm).symm
    _ = uncoord V (f z) (coord V (f z) (f z)) := congrArg (uncoord V (f z)) e
    _ = f z := uncoord_coord V (f z) (mem_chart_source V (f z))

end Constancy

section Vertical

variable {E V A B G Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
  [MulAction G Y]

/-- Along a vertical polydisc the inverse chart has velocity in the common
kernel, so every orbit map is constant there. -/
private theorem orbit_vertical
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    {t : ℝ} {W : Set G} {c : G → A × B} {j : A × B → G}
    (h : BiChart E W (polydiscs A B t) c j)
    (hk : ∀ g ∈ W, (du E c g).ker = commonKernel E V G Y g)
    (u : A) (hu : u ∈ Metric.ball (0 : A) t) (y : Y)
    {v w : B} (hv : v ∈ Metric.ball (0 : B) t) (hw : w ∈ Metric.ball (0 : B) t) :
    j (u, v) • y = j (u, w) • y := by
  let f := fun b : B => j (u, b) • y
  refine constant_ball V f (t := t) ?_ hv hw
  intro b hb
  let p : A × B := (u, b)
  have hp : p ∈ polydiscs A B t := ⟨hu, hb⟩
  let g := j p
  let i := fun z : B => (u, z)
  let l : B →L[ℂ] A × B := (0 : B →L[ℂ] A).prod (ContinuousLinearMap.id ℂ B)
  have di : HasFDerivAt i l b := by
    have dc : HasFDerivAt (fun _ : B => u) (0 : B →L[ℂ] A) b :=
      hasFDerivAt_const _ _
    exact dc.prodMk (hasFDerivAt_id (𝕜 := ℂ) b)
  have hj := h.back p hp
  have cf : ContinuousAt f b :=
    (firstHolo ha y).1.continuousAt.comp (hj.1.comp di.continuousAt)
  let k := fun x : G => coord V (g • y) (x • y)
  have dk : DifferentiableAt ℂ (k ∘ uncoord E g) 0 := (firstHolo ha y).2 g
  have d := chain E (q := j) (k := k) (p := p) (x := g) rfl hj.1 hj.2 dk
  let L := fderiv ℂ (k ∘ uncoord E g) 0
  let M := fderiv ℂ (coord E g ∘ j) p
  have df : HasFDerivAt (coord V (f b) ∘ f) ((L.comp M).comp l) b := d.comp b di
  have hz : (L.comp M).comp l = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    have hm : M (l z) ∈ commonKernel E V G Y g := by
      rw [← hk g (h.mapsInv p hp), LinearMap.mem_ker]
      exact rightD h hp (l z)
    exact (mem_common E V G Y g _).mp hm y
  rw [hz] at df
  exact ⟨cf, df⟩

private theorem separates
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y))
    {t : ℝ} {W : Set G} {c : G → A × B} {j : A × B → G}
    (h : BiChart E W (polydiscs A B t) c j)
    (hk : ∀ g ∈ W, (du E c g).ker = commonKernel E V G Y g)
    (he : ∀ g h : G, (∀ y : Y, g • y = h • y) → (c g).1 = (c h).1)
    (g : G) (hg : g ∈ W) (k : G) (hk' : k ∈ W) :
    leftCoset (ineffective G Y) g = leftCoset (ineffective G Y) k ↔
      (c g).1 = (c k).1 := by
  rw [coset_orbits G Y]
  refine ⟨he g k, ?_⟩
  intro eq y
  have mg := h.maps g hg
  have mk := h.maps k hk'
  have e := orbit_vertical ha h hk (c g).1 mg.1 y mg.2 mk.2
  have eg : j ((c g).1, (c g).2) = g := h.left g hg
  have ek : j ((c g).1, (c k).2) = k := by
    rw [eq]
    exact h.left k hk'
  rw [eg, ek] at e
  exact e

end Vertical

section Closedness

/-- Local Hausdorff charts already suffice for closed singletons. -/
private theorem point_closed (V : Type*) [NormedAddCommGroup V]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y] (y : Y) :
    IsClosed ({y} : Set Y) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change z ≠ y at hz
  change ∀ᶠ x in 𝓝 z, x ≠ y
  let c := chartAt V z
  have hz' : z ∈ c.source := mem_chart_source V z
  by_cases hy : y ∈ c.source
  · have ne : c z ≠ c y := fun e => hz (c.injOn hz' hy e)
    have hn : ({c y} : Set V)ᶜ ∈ 𝓝 (c z) := isClosed_singleton.isOpen_compl.mem_nhds ne
    have he : ∀ᶠ x in 𝓝 z, c x ≠ c y := (c.continuousAt hz') hn
    exact he.mono fun _ h e => h (congrArg c e)
  · have he : ∀ᶠ x in 𝓝 z, x ∈ c.source := c.open_source.mem_nhds hz'
    exact he.mono fun _ h e => hy (e ▸ h)

private theorem ineffective_closed {E V G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y]
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    IsClosed (ineffective G Y : Set G) := by
  have e : (ineffective G Y : Set G) =
      ⋂ y : Y, (fun g : G => g • y) ⁻¹' ({y} : Set Y) := by
    apply Set.ext
    intro g
    change (∀ y : Y, g • y = y) ↔ g ∈ ⋂ y : Y, (fun a : G => a • y) ⁻¹' ({y} : Set Y)
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [e]
  exact isClosed_iInter fun y => (point_closed V y).preimage (firstHolo ha y).1

end Closedness

section Translation

variable {E G P A B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

def shiftSet (W : Set G) (a : G) : Set G := {x | a⁻¹ * x ∈ W}

def shiftC (c : G → P) (a x : G) : P := c (a⁻¹ * x)

def shiftJ (j : P → G) (a : G) (p : P) : G := a * j p

def subCoord (c : G → A × B) (a x : G) : B := (shiftC c a x).2

def subParam (j : A × B → G) (a : G) (v : B) : G := shiftJ j a (0, v)

private theorem left_regular (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    (a : G) : ChartDiff E E (fun x : G => a * x) := by
  constructor
  · exact hm.1.comp (show Continuous (fun x : G => (a, x)) by fun_prop)
  · intro x
    obtain ⟨U, ho, h0, hd⟩ := hm.2 a x
    have he : localMap E E (fun u : G => a * u) x =
        jointCoords E E E (fun (g h : G) => g * h) a x ∘
          (fun v : E => ((0 : E), v)) := by
      funext v
      simp only [localMap, Function.comp_apply, jointCoords, uncoord_zero]
    rw [he]
    exact (hd.differentiableAt (ho.mem_nhds h0)).comp (0 : E)
      (show DifferentiableAt ℂ (fun v : E => ((0 : E), v)) 0 by fun_prop)

private theorem translated (hm : HolomorphicPair E E E (fun (g h : G) => g * h))
    {W : Set G} {D : Set P} {c : G → P} {j : P → G}
    (h : BiChart E W D c j) (a : G) :
    BiChart E (shiftSet W a) D (shiftC c a) (shiftJ j a) := by
  have f := left_regular hm a⁻¹
  have k := left_regular hm a
  refine ⟨h.openW.preimage f.1, h.openD, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact h.maps (a⁻¹ * x) hx
  · intro p hp
    change a⁻¹ * (a * j p) ∈ W
    rw [← mul_assoc, inv_mul_cancel, one_mul]
    exact h.mapsInv p hp
  · intro x hx
    change a * j (c (a⁻¹ * x)) = x
    rw [h.left (a⁻¹ * x) hx, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro p hp
    change c (a⁻¹ * (a * j p)) = p
    rw [← mul_assoc, inv_mul_cancel, one_mul, h.right p hp]
  · intro x hx
    exact (h.ct (a⁻¹ * x) hx).comp f.1.continuousAt
  · intro x hx
    have d := (uncoord_hol E x).after f
    refine d.post (k := c) ?_
    simp only [Function.comp_apply, uncoord_zero]
    exact h.forward (a⁻¹ * x) hx
  · intro p hp
    exact (h.back p hp).after k

private theorem InChart.pairMul {q r : P → G} {p : P}
    (hq : InChart E q p) (hr : InChart E r p)
    (hm : HolomorphicPair E E E (fun (g h : G) => g * h)) :
    InChart E (fun z => q z * r z) p := by
  have ct : ContinuousAt (fun z => (q z, r z)) p := hq.1.prodMk hr.1
  refine ⟨hm.1.continuousAt.comp ct, ?_⟩
  obtain ⟨U, ho, h0, hd⟩ := hm.2 (q p) (r p)
  let v := fun z => (coord E (q p) (q z), coord E (r p) (r z))
  have dv : DifferentiableAt ℂ v p := hq.2.prodMk hr.2
  have hv : v p = (0, 0) := Prod.ext (sub_self _) (sub_self _)
  have dj : DifferentiableAt ℂ
      (jointCoords E E E (fun (g h : G) => g * h) (q p) (r p)) (v p) := by
    rw [hv]
    exact hd.differentiableAt (ho.mem_nhds h0)
  have mq : ∀ᶠ z in 𝓝 p, q z ∈ (chartAt E (q p)).source :=
    hq.1 ((chartAt E (q p)).open_source.mem_nhds (mem_chart_source E (q p)))
  have mr : ∀ᶠ z in 𝓝 p, r z ∈ (chartAt E (r p)).source :=
    hr.1 ((chartAt E (r p)).open_source.mem_nhds (mem_chart_source E (r p)))
  refine ((dj.comp p dv).hasFDerivAt.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [mq, mr] with z hz hz'
  simp only [Function.comp_apply, jointCoords, v, uncoord_coord E (q p) hz,
    uncoord_coord E (r p) hz']

private theorem param_differentiable {W : Set G} {t : ℝ}
    {c : G → A × B} {j : A × B → G} {a : G}
    (h : BiChart E (shiftSet W a) (polydiscs A B t) (shiftC c a) (shiftJ j a))
    (ht : 0 < t) {u : P → B} {p : P}
    (du' : DifferentiableAt ℂ u p) (hu : u p ∈ Metric.ball (0 : B) t) :
    InChart E (subParam j a ∘ u) p := by
  have d : DifferentiableAt ℂ (fun z : P => ((0 : A), u z)) p :=
    (show DifferentiableAt ℂ (fun _ : P => (0 : A)) p by fun_prop).prodMk du'
  have hp : ((0 : A), u p) ∈ polydiscs A B t := ⟨Metric.mem_ball_self ht, hu⟩
  exact InChart.precomp (E := E) (q := shiftJ j a)
    (w := fun z : P => ((0 : A), u z)) (p := p) (h.back _ hp) d

/-- The local normal form of an embedded complex Lie subgroup. The charts
are ambient biholomorphisms, the subgroup is the zero slice, and the
induced charts on the subgroup have holomorphic changes and group laws. -/
structure EmbeddedLieCharts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (N : Subgroup G) (W : Set G) (t : ℝ) (c : G → A × B) (j : A × B → G) : Prop where
  centers : ∀ a ∈ N, a ∈ shiftSet W a ∧ shiftC c a a = 0
  ambient : ∀ a ∈ N,
    BiChart E (shiftSet W a) (polydiscs A B t) (shiftC c a) (shiftJ j a)
  normalForm : ∀ a ∈ N, ∀ x ∈ shiftSet W a,
    x ∈ N ↔ (shiftC c a x).1 = 0
  image : ∀ a ∈ N, subParam j a '' Metric.ball (0 : B) t = shiftSet W a ∩ (N : Set G)
  coordinateChanges : ∀ a ∈ N, ∀ b ∈ N, ∀ v ∈ Metric.ball (0 : B) t,
    subParam j a v ∈ shiftSet W b →
      DifferentiableAt ℂ (subCoord c b ∘ subParam j a) v
  multiply : ∀ a ∈ N, ∀ b ∈ N, ∀ m ∈ N,
    ∀ u ∈ Metric.ball (0 : B) t, ∀ v ∈ Metric.ball (0 : B) t,
    subParam j a u * subParam j b v ∈ shiftSet W m →
      DifferentiableAt ℂ (fun p : B × B =>
        subCoord c m (subParam j a p.1 * subParam j b p.2)) (u, v)
  invert : ∀ a ∈ N, ∀ m ∈ N, ∀ u ∈ Metric.ball (0 : B) t,
    (subParam j a u)⁻¹ ∈ shiftSet W m →
      DifferentiableAt ℂ (fun z : B => subCoord c m (subParam j a z)⁻¹) u

private theorem embedded
    (hG : HolomorphicPair E E E (fun (g h : G) => g * h) ∧
      ChartDiff E E (fun g : G => g⁻¹))
    {N : Subgroup G} {W : Set G} {t : ℝ} {c : G → A × B} {j : A × B → G}
    (ht : 0 < t) (h1 : (1 : G) ∈ W) (hc : c 1 = 0)
    (h : BiChart E W (polydiscs A B t) c j)
    (hs : ∀ x ∈ W, x ∈ N ↔ (c x).1 = 0) :
    EmbeddedLieCharts E N W t c j := by
  have H (a : G) := translated hG.1 h a
  have slice (a : G) (ha : a ∈ N) (x : G) (hx : x ∈ shiftSet W a) :
      x ∈ N ↔ (shiftC c a x).1 = 0 := by
    have e : x ∈ N ↔ a⁻¹ * x ∈ N := by
      constructor
      · exact fun h' => N.mul_mem (N.inv_mem ha) h'
      · intro h'
        have hh := N.mul_mem ha h'
        rwa [← mul_assoc, mul_inv_cancel, one_mul] at hh
    exact e.trans (hs _ hx)
  have dc (a x : G) (hx : x ∈ shiftSet W a) :
      DifferentiableAt ℂ (subCoord c a ∘ uncoord E x) 0 :=
    (ContinuousLinearMap.snd ℂ A B).differentiableAt.comp (0 : E) ((H a).forward x hx)
  have dp (a : G) (v : B) (hv : v ∈ Metric.ball (0 : B) t) :
      InChart E (subParam j a) v :=
    param_differentiable (H a) ht (u := id) (p := v) (by fun_prop) hv
  refine ⟨?_, fun a _ => H a, slice, ?_, ?_, ?_, ?_⟩
  · intro a _
    change a⁻¹ * a ∈ W ∧ c (a⁻¹ * a) = 0
    rw [inv_mul_cancel]
    exact ⟨h1, hc⟩
  · intro a ha
    apply Set.ext
    intro x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hm : ((0 : A), v) ∈ polydiscs A B t := ⟨Metric.mem_ball_self ht, hv⟩
      have hx := (H a).mapsInv _ hm
      refine ⟨hx, (slice a ha _ hx).mpr ?_⟩
      exact congrArg Prod.fst ((H a).right _ hm)
    · rintro ⟨hx, hx'⟩
      refine ⟨(shiftC c a x).2, ((H a).maps _ hx).2, ?_⟩
      have eq : ((0 : A), (shiftC c a x).2) = shiftC c a x :=
        Prod.ext ((slice a ha x hx).mp hx').symm rfl
      change shiftJ j a ((0 : A), (shiftC c a x).2) = x
      rw [eq, (H a).left x hx]
  · intro a _ b _ v hv hm
    exact (dp a v hv).post (k := subCoord c b) (dc b _ hm)
  · intro a _ b _ m _ u hu v hv hm
    have da : InChart E (subParam j a ∘ Prod.fst) (u, v) :=
      param_differentiable (H a) ht (u := fun p : B × B => p.1) (p := (u, v))
        (by fun_prop) hu
    have db : InChart E (subParam j b ∘ Prod.snd) (u, v) :=
      param_differentiable (H b) ht (u := fun p : B × B => p.2) (p := (u, v))
        (by fun_prop) hv
    exact (da.pairMul db hG.1).post (k := subCoord c m) (dc m _ hm)
  · intro a _ m _ u hu hm
    exact ((dp a u hu).after hG.2).post (k := subCoord c m) (dc m _ hm)

end Translation

section Tangent

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- Tangent vectors at one, represented by velocities of complex curves
whose germs have image in the subgroup. -/
def tangentVectors (N : Subgroup G) : Set E :=
  {v | ∃ (γ : ℂ → G) (l : ℂ →L[ℂ] E),
    γ 0 = 1 ∧ ContinuousAt γ 0 ∧ (∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ N) ∧
    HasFDerivAt (coord E (1 : G) ∘ γ) l 0 ∧ l 1 = v}

variable {E} {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {N : Subgroup G} {W : Set G} {D : Set (A × B)}
  {c : G → A × B} {j : A × B → G}

private theorem inverse_derivative (h1 : (1 : G) ∈ W) (hc : c 1 = 0)
    (h : BiChart E W D c j) :
    ∀ v : E, fderiv ℂ (coord E (1 : G) ∘ j) 0
      (fderiv ℂ (c ∘ uncoord E (1 : G)) 0 v) = v := by
  let F := c ∘ uncoord E (1 : G)
  let H := coord E (1 : G) ∘ j
  have dF : DifferentiableAt ℂ F 0 := h.forward _ h1
  have f0 : F 0 = 0 := by simp only [F, Function.comp_apply, uncoord_zero, hc]
  have hd0 : (0 : A × B) ∈ D := by rw [← hc]; exact h.maps _ h1
  have hj : j 0 = 1 := by rw [← hc]; exact h.left _ h1
  have dh : DifferentiableAt ℂ H 0 := by
    have dh' := (h.back _ hd0).2
    rw [hj] at dh'
    exact dh'
  have dH : HasFDerivAt H (fderiv ℂ H 0) (F 0) := by
    rw [f0]
    exact dh.hasFDerivAt
  have he : (id : E → E) =ᶠ[𝓝 (0 : E)] H ∘ F := by
    have hm : ∀ᶠ v in 𝓝 (0 : E), uncoord E (1 : G) v ∈ W :=
      (uncoord_tendsto E (1 : G)) (h.openW.mem_nhds h1)
    filter_upwards [hm, coord_uncoord E (1 : G)] with v hv hv'
    change v = coord E (1 : G) (j (c (uncoord E 1 v)))
    rw [h.left _ hv]
    exact hv'.symm
  have e := ((dH.comp (0 : E) dF.hasFDerivAt).congr_of_eventuallyEq he).unique
    (hasFDerivAt_id (𝕜 := ℂ) (0 : E))
  exact fun v => DFunLike.congr_fun e v

private theorem tangent_slice (h1 : (1 : G) ∈ W) (hc : c 1 = 0)
    (h : BiChart E W D c j) (hs : ∀ x ∈ W, x ∈ N ↔ (c x).1 = 0) :
    tangentVectors E N = ((du E c 1).ker : Set E) := by
  apply Set.ext
  intro v
  constructor
  · rintro ⟨γ, l, hγ, ct, hn, dγ, hl⟩
    let u := fun g : G => (c g).1
    have d : DifferentiableAt ℂ (u ∘ uncoord E (1 : G)) 0 :=
      (ContinuousLinearMap.fst ℂ A B).differentiableAt.comp (0 : E) (h.forward _ h1)
    have hd := chain E (q := γ) (k := u) hγ ct dγ.differentiableAt d
    rw [dγ.fderiv] at hd
    have hw : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ W :=
      ct (h.openW.mem_nhds (by rw [hγ]; exact h1))
    have he : (fun _ : ℂ => (0 : A)) =ᶠ[𝓝 (0 : ℂ)] u ∘ γ := by
      filter_upwards [hw, hn] with z hz hz'
      exact ((hs _ hz).mp hz').symm
    have eq := (hd.congr_of_eventuallyEq he).unique (0 : ℂ →L[ℂ] A).hasFDerivAt
    change du E c 1 v = 0
    rw [← hl]
    exact DFunLike.congr_fun eq (1 : ℂ)
  · intro hv
    let F := c ∘ uncoord E (1 : G)
    let H := coord E (1 : G) ∘ j
    let w := fderiv ℂ F 0 v
    have dF : DifferentiableAt ℂ F 0 := h.forward _ h1
    have hw : w.1 = 0 := by
      change fderiv ℂ ((ContinuousLinearMap.fst ℂ A B) ∘ F) 0 v = 0 at hv
      rw [((ContinuousLinearMap.fst ℂ A B).hasFDerivAt.comp
        (0 : E) dF.hasFDerivAt).fderiv] at hv
      exact hv
    have hd0 : (0 : A × B) ∈ D := by rw [← hc]; exact h.maps _ h1
    have hj : j 0 = 1 := by rw [← hc]; exact h.left _ h1
    have dh : DifferentiableAt ℂ H 0 := by
      have hh := (h.back _ hd0).2
      rw [hj] at hh
      exact hh
    let q : ℂ →L[ℂ] A × B := (ContinuousLinearMap.id ℂ ℂ).smulRight w
    have q0 : q (0 : ℂ) = 0 := map_zero q
    have hq : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ D :=
      q.continuous.continuousAt (h.openD.mem_nhds (by rw [q0]; exact hd0))
    refine ⟨j ∘ q, (fderiv ℂ H 0).comp q, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.comp_apply, q0, hj]
    · have cj : ContinuousAt j (q 0) := by rw [q0]; exact (h.back _ hd0).1
      exact cj.comp q.continuous.continuousAt
    · filter_upwards [hq] with z hz
      apply (hs _ (h.mapsInv _ hz)).mpr
      rw [h.right _ hz]
      change z • w.1 = 0
      rw [hw, smul_zero]
    · have d : HasFDerivAt H (fderiv ℂ H 0) (q 0) := by
        rw [q0]
        exact dh.hasFDerivAt
      exact d.comp (0 : ℂ) q.hasFDerivAt
    · change fderiv ℂ H 0 ((1 : ℂ) • w) = v
      rw [one_smul]
      exact inverse_derivative h1 hc h v

end Tangent

end CosetChart

open CosetChart

/-- Local holomorphic product coordinates separating the cosets of the
kernel of a holomorphic action. The first coordinate has differential
kernel K. The translated zero slices exhibit the closed normal subgroup
as an embedded complex Lie subgroup with identity tangent space K. -/
theorem actionKernelCosetCoordinates
    {E V G Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold 𝓘(ℂ, E) 1 G]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ, V) 1 Y]
    [MulAction G Y]
    (hG : HolomorphicPair E E E (fun (g h : G) => g * h) ∧
      ChartDiff E E (fun g : G => g⁻¹))
    (ha : HolomorphicPair E V V (fun (g : G) (y : Y) => g • y)) :
    let d := Module.finrank ℂ E
    let K := commonKernel E V G Y 1
    let r := d - Module.finrank ℂ K
    let A := Fin r → ℂ
    let B := Fin (d - r) → ℂ
    let N := ineffective G Y
    N.Normal ∧ IsClosed (N : Set G) ∧ tangentVectors E N = (K : Set E) ∧
    ∃ t : ℝ, 0 < t ∧ ∃ (W : Set G) (c : G → A × B) (j : A × B → G),
      (1 : G) ∈ W ∧ c 1 = 0 ∧ BiChart E W (polydiscs A B t) c j ∧
      (∀ g ∈ W, ∀ h ∈ W, leftCoset N g = leftCoset N h ↔ (c g).1 = (c h).1) ∧
      (du E c 1).ker = K ∧ EmbeddedLieCharts E N W t c j := by
  classical
  let d := Module.finrank ℂ E
  let K := commonKernel E V G Y (1 : G)
  let r := d - Module.finrank ℂ K
  let A := Fin r → ℂ
  let B := Fin (d - r) → ℂ
  let N := ineffective G Y
  obtain ⟨s, hs⟩ := (finiteOrbitDifferentialTest hG ha).2.2
  have hA : Module.finrank ℂ A = r := by simp [A]
  have hB : Module.finrank ℂ B = d - r := by simp [B]
  have hr (g : G) : Module.finrank ℂ (testD E V s g).range = Module.finrank ℂ A :=
    (hs g).2.2.trans hA.symm
  have hdim : Module.finrank ℂ (testD E V s (1 : G)).ker = Module.finrank ℂ B := by
    have h := LinearMap.finrank_range_add_finrank_ker (testD E V s (1 : G))
    rw [(hs 1).2.2] at h
    change r + Module.finrank ℂ (testD E V s (1 : G)).ker = d at h
    rw [hB]
    exact (Nat.add_sub_cancel_left r _).symm.trans (congrArg (fun m : ℕ => m - r) h)
  obtain ⟨t, ht, W, c, j, h1, hc, hchart, hinc, he⟩ :=
    regular_chart (A := A) (B := B) ha s (hr 1) hdim
  have hk (g : G) (hg : g ∈ W) : (du E c g).ker = commonKernel E V G Y g := by
    have hi : (testD E V s g).ker ≤ (du E c g).ker := by
      rw [(hs g).1]
      exact hinc g hg
    exact (kernel_by_rank hi (du_surjective hchart g hg) (hr g)).trans (hs g).1
  have sep : ∀ g ∈ W, ∀ h ∈ W,
      leftCoset N g = leftCoset N h ↔ (c g).1 = (c h).1 :=
    separates ha hchart hk he
  have slice (g : G) (hg : g ∈ W) : g ∈ N ↔ (c g).1 = 0 := by
    have eq := (coset_orbits G Y g (1 : G)).symm.trans (sep g hg 1 h1)
    have hzero : (c 1).1 = (0 : A) := congrArg Prod.fst hc
    rw [hzero] at eq
    simp only [one_smul] at eq
    change (∀ y : Y, g • y = y) ↔ (c g).1 = 0
    exact eq
  have tangent : tangentVectors E N = (K : Set E) := by
    have eq := tangent_slice h1 hc hchart slice
    rw [hk 1 h1] at eq
    exact eq
  exact ⟨ineffective_normal G Y, ineffective_closed ha, tangent,
    t, ht, W, c, j, h1, hc, hchart, sep, hk 1 h1,
    embedded hG ht h1 hc hchart slice⟩

end NzLean.HolomorphicConnections

end
