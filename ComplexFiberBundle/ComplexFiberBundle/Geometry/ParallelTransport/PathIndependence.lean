import ComplexFiberBundle.Geometry.HolomorphicConnections.HolomorphicBundleConnection
import ComplexFiberBundle.Geometry.ParallelTransport.SmoothCompleteProducts
import ComplexFiberBundle.Geometry.ParallelTransport.FlatFirstIntegral
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Li–Sheng, arXiv:2602.13838v3, §3.2, Lemma 3.17
(lem:Path_Independence_Flat).

The bundle charts have the entire product as target. The adapted
coordinate atlas and its holomorphic inverses describe the coordinates
in which the holomorphic splitting is given. Its curvature is the
bracket of lifts of constant coordinate vector fields.

The project's flat_firstIntegral theorem supplies holomorphic Frobenius
first integrals from this curvature equation. Pairing a first integral
with the bundle projection gives the transverse coordinates used in the
proof. Smooth completeness is applied to the original differential
splitting, restricted to real scalars.

The endpoint of the lifted homotopy is locally constant because a plaque
meets a fixed fiber in at most one point. The argument works for
continuous relative homotopies, using smooth radial paths for continuation.

The parent Theorem 3.21 additionally requires holomorphic dependence
of transport on the fiber point and the reconstruction and comparison
of holomorphic bundles and representations.
-/

noncomputable section

open Set Filter
open NonlinearHodge NonlinearHodge.PaperGeometry
open FlatCharts Suspension
open scoped Manifold Topology ContDiff unitInterval

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
attribute [local instance] Submersion.underlyingRealManifold

namespace NzLean.HolomorphicConnections

universe u

/-- The strict derivative needed for the inverse function theorem.
Apply the one-variable Cauchy estimate to the remainder on complex
lines, then use the real mean value estimate on a smaller ball. -/
private theorem strictOfHolomorphic
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    {g : E → F} {a : E} {L : E →L[ℂ] F}
    (ha : HasFDerivAt g L a)
    (hd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ g z) :
    HasStrictFDerivAt g L a := by
  let R : E → F := fun z => g z - g a - (L z - L a)
  have dR (z : E) (hz : DifferentiableAt ℂ g z) :
      HasFDerivAt R (fderiv ℂ g z - L) z :=
    (hz.hasFDerivAt.sub_const (g a)).sub (L.hasFDerivAt.sub_const (L a))
  apply hasStrictFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have rem : ∀ᶠ z in 𝓝 a, ‖R z‖ ≤ ε / 2 * ‖z - a‖ := by
    have h := (hasFDerivAt_iff_isLittleO.mp ha).bound (half_pos hε)
    filter_upwards [h] with z hz
    simpa only [R, map_sub] using hz
  have hn : {z : E | DifferentiableAt ℂ g z ∧ ‖R z‖ ≤ ε / 2 * ‖z - a‖} ∈ 𝓝 a :=
    hd.and rem
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hn
  let r := δ / 3
  have hr : 0 < r := by
    dsimp [r]
    linarith only [hδ]
  have inner (z : E) (hz : ‖z - a‖ ≤ 2 * r) :
      DifferentiableAt ℂ g z ∧ ‖R z‖ ≤ ε * r := by
    have hm : z ∈ Metric.ball a δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp [r] at hz
      linarith only [hz, hδ]
    refine ⟨(hs hm).1, (hs hm).2.trans ?_⟩
    calc
      ε / 2 * ‖z - a‖ ≤ ε / 2 * (2 * r) :=
        mul_le_mul_of_nonneg_left hz (half_pos hε).le
      _ = ε * r := by ring
  have near (z : E) (hz : z ∈ Metric.ball a r) : ‖z - a‖ < r := by
    rwa [Metric.mem_ball, dist_eq_norm] at hz
  have dz (z : E) (hz : z ∈ Metric.ball a r) :
      HasFDerivAt R (fderiv ℂ g z - L) z := by
    apply dR
    exact (inner z (by linarith only [near z hz, hr])).1
  have dr (z : E) (hz : z ∈ Metric.ball a r) :
      HasFDerivWithinAt R ((fderiv ℂ g z - L).restrictScalars ℝ)
        (Metric.ball a r) z :=
    ((dz z hz).restrictScalars ℝ).hasFDerivWithinAt
  have nr (z : E) (hz : z ∈ Metric.ball a r) :
      ‖(fderiv ℂ g z - L).restrictScalars ℝ‖ ≤ ε := by
    refine ((fderiv ℂ g z - L).restrictScalars ℝ).opNorm_le_bound hε.le ?_
    intro v
    change ‖(fderiv ℂ g z - L) v‖ ≤ ε * ‖v‖
    by_cases hv : v = 0
    · simp [hv]
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let ρ := r / ‖v‖
    have hρ : 0 < ρ := div_pos hr hp
    let line : ℂ → E := fun t => z + t • v
    have line0 : line 0 = z := by simp [line]
    have dl (t : ℂ) : HasDerivAt line v t := by
      simpa only [line, one_smul] using
        (((hasDerivAt_id' t).smul_const v).const_add z)
    have disk (t : ℂ) (ht : t ∈ Metric.closedBall (0 : ℂ) ρ) :
        DifferentiableAt ℂ g (line t) ∧ ‖R (line t)‖ ≤ ε * r := by
      apply inner
      have ht' : ‖t‖ ≤ ρ := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using ht
      have htv : ‖t • v‖ ≤ r := by
        rw [norm_smul]
        exact (le_div_iff₀ hp).mp ht'
      have eq : line t - a = (z - a) + t • v := by
        dsimp [line]
        abel
      rw [eq]
      exact (norm_add_le _ _).trans (by linarith only [near z hz, htv])
    have hdisk : DifferentiableOn ℂ (R ∘ line) (Metric.closedBall (0 : ℂ) ρ) := by
      intro t ht
      exact ((dR (line t) (disk t ht).1).differentiableAt.comp t
        (dl t).differentiableAt).differentiableWithinAt
    have hcl : DiffContOnCl ℂ (R ∘ line) (Metric.ball (0 : ℂ) ρ) :=
      ⟨hdisk.mono Metric.ball_subset_closedBall,
        hdisk.continuousOn.mono
          (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)⟩
    have hsp : ∀ t ∈ Metric.sphere (0 : ℂ) ρ, ‖(R ∘ line) t‖ ≤ ε * r := by
      intro t ht
      have ht' : dist t (0 : ℂ) = ρ := ht
      exact (disk t ht'.le).2
    have est : ‖deriv (R ∘ line) (0 : ℂ)‖ ≤ ε * r / ρ := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le <;> assumption
    have d0 : HasFDerivAt R (fderiv ℂ g z - L) (line 0) := by
      rw [line0]
      exact dz z hz
    have deriv0 : HasDerivAt (R ∘ line) ((fderiv ℂ g z - L) v) (0 : ℂ) :=
      d0.comp_hasDerivAt 0 (dl 0)
    rw [deriv0.deriv] at est
    refine est.trans (le_of_eq ?_)
    dsimp [ρ]
    field_simp [hr.ne', hp.ne']
  have cv : Convex ℝ (Metric.ball a r) := convex_ball _ _
  have nh : Metric.ball a r ×ˢ Metric.ball a r ∈ 𝓝 (a, a) :=
    mem_nhds_prod_iff.mpr ⟨_, Metric.ball_mem_nhds a hr,
      _, Metric.ball_mem_nhds a hr, fun _ h => h⟩
  filter_upwards [nh] with p hp
  have bound := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (C := ε) dr nr hp.2 hp.1
  have eq : g p.1 - g p.2 - L (p.1 - p.2) = R p.1 - R p.2 := by
    simp only [R, map_sub]
    abel
  change ‖g p.1 - g p.2 - L (p.1 - p.2)‖ ≤ ε * ‖p.1 - p.2‖
  rw [eq]
  exact bound

private theorem propagate {J : Set I} (hJ : IsPreconnected J) {P : I → Prop}
    (loc : ∀ a ∈ J, ∀ᶠ b in 𝓝 a, P b ↔ P a)
    {a b : I} (ha : a ∈ J) (hb : b ∈ J) (h : P a) : P b := by
  by_contra hn
  let U := interior {z : I | P z}
  let V := interior {z : I | ¬ P z}
  have pos (z : I) (hz : z ∈ J) (hz' : P z) : z ∈ U :=
    mem_interior_iff_mem_nhds.mpr ((loc z hz).mono fun _ e => e.mpr hz')
  have neg (z : I) (hz : z ∈ J) (hz' : ¬ P z) : z ∈ V :=
    mem_interior_iff_mem_nhds.mpr ((loc z hz).mono fun _ e hp => hz' (e.mp hp))
  have cov : J ⊆ U ∪ V := by
    intro z hz
    by_cases hp : P z
    · exact Or.inl (pos z hz hp)
    · exact Or.inr (neg z hz hp)
  obtain ⟨z, _, hu, hv⟩ := hJ U V isOpen_interior isOpen_interior cov
    ⟨a, ha, pos a ha h⟩ ⟨b, hb, neg b hb hn⟩
  have nz : ¬ P z := interior_subset hv
  exact nz (interior_subset hu)

private theorem nearbyIntervals {t : I} {W : Set I} (hw : W ∈ 𝓝 t) :
    ∀ᶠ r in 𝓝 t, Icc (min t r) (max t r) ⊆ W := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hw
  filter_upwards [Metric.ball_mem_nhds t hε] with r hr
  intro z hz
  apply he
  change dist r.val t.val < ε at hr
  change dist z.val t.val < ε
  rw [Real.dist_eq, abs_lt] at hr ⊢
  rcases le_total t r with h | h
  · rw [min_eq_left h, max_eq_right h] at hz
    have ht : t.val ≤ z.val := hz.1
    have hu : z.val ≤ r.val := hz.2
    constructor <;> linarith only [hε, hr.1, hr.2, ht, hu]
  · rw [min_eq_right h, max_eq_left h] at hz
    have ht : r.val ≤ z.val := hz.1
    have hu : z.val ≤ t.val := hz.2
    constructor <;> linarith only [hε, hr.1, hr.2, ht, hu]

private theorem agreeOnInterval {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {l m : I → Z} {J : Set I} (hJ : IsPreconnected J)
    (cl : ∀ r ∈ J, ContinuousAt l r) (cm : ∀ r ∈ J, ContinuousAt m r)
    (loc : ∀ r ∈ J, l r = m r → l =ᶠ[𝓝 r] m)
    {a b : I} (ha : a ∈ J) (hb : b ∈ J) (he : l a = m a) : l b = m b := by
  refine propagate hJ (P := fun r => l r = m r) ?_ ha hb he
  intro t ht
  by_cases h : l t = m t
  · filter_upwards [loc t ht h] with r hr
    exact iff_of_true hr h
  · obtain ⟨U, V, hu, hv, htu, htv, hd⟩ := t2_separation h
    have eu : l ⁻¹' U ∈ 𝓝 t := (cl t ht) (hu.mem_nhds htu)
    have ev : m ⁻¹' V ∈ 𝓝 t := (cm t ht) (hv.mem_nhds htv)
    filter_upwards [eu, ev] with r hr hr'
    refine iff_of_false ?_ h
    intro eq
    apply Set.disjoint_left.mp hd (show l r ∈ U from hr)
    rw [eq]
    exact hr'

/-- Smoothness up to both endpoints, expressed with the real extension
convention used for the lifted differential equation. -/
def SmoothPathIn (B : ComplexManifold.{u}) (γ : I → B.carrier) : Prop :=
  ∃ g : ℝ → B.carrier,
    (∀ t ∈ unitInterval, ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,B.model) ∞ g t) ∧
    ∀ r : I, g r.val = γ r

private theorem smoothContinuous {B : ComplexManifold.{u}} {γ : I → B.carrier}
    (h : SmoothPathIn B γ) : Continuous γ := by
  obtain ⟨g, hg, he⟩ := h
  have eq : γ = g ∘ (fun r : I => r.val) := funext fun r => (he r).symm
  rw [eq]
  refine continuous_iff_continuousAt.mpr ?_
  intro r
  have hv : ContinuousAt (fun z : I => z.val) r := continuous_subtype_val.continuousAt
  exact Filter.Tendsto.comp (hg r.val r.property).continuousAt hv

/-- Smooth segments in a prescribed coordinate neighborhood, varying
continuously with their terminal point. -/
private theorem radial (B : ComplexManifold.{u}) (b : B.carrier)
    {W : Set B.carrier} (hw : W ∈ 𝓝 b) :
    ∃ U : Set B.carrier, IsOpen U ∧ b ∈ U ∧
      ∀ p ∈ U, ∃ H : B.carrier → I → B.carrier,
        (∀ a, SmoothPathIn B (H a)) ∧
        (∀ a, H a 0 = p) ∧ (∀ a ∈ U, H a 1 = a) ∧
        (∀ t, H p t = p) ∧ (∀ a t, H a t ∈ W) ∧
        ∀ a ∈ U, ∀ t, ContinuousAt (fun z : B.carrier × I => H z.1 z.2) (a,t) := by
  classical
  let e := chartAt B.model b
  have hb : b ∈ e.source := mem_chart_source B.model b
  have htb : e b ∈ e.target := e.map_source hb
  have hw' : W ∈ 𝓝 (e.symm (e b)) := by
    rw [e.left_inv hb]
    exact hw
  have hn : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e b) :=
    inter_mem (e.open_target.mem_nhds htb) ((e.symm.continuousAt htb) hw')
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let U := e.source ∩ e ⁻¹' Metric.ball (e b) r
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro a ha
    have hem : e a ∈ Metric.ball (e b) r := ha.2
    have pre : e ⁻¹' Metric.ball (e b) r ∈ 𝓝 a :=
      (e.continuousAt ha.1) (Metric.isOpen_ball.mem_nhds hem)
    exact inter_mem (e.open_source.mem_nhds ha.1) pre
  have hbU : b ∈ U := ⟨hb, Metric.mem_ball_self hr⟩
  refine ⟨U, ho, hbU, ?_⟩
  intro p hp
  let k : B.carrier → B.carrier := fun a => if a ∈ U then a else p
  have fixK (a : B.carrier) (ha : a ∈ U) : k a = a := ite_eq_left ha
  have hk (a : B.carrier) : k a ∈ U := by
    by_cases ha : a ∈ U
    · rw [fixK a ha]
      exact ha
    · change (if a ∈ U then a else p) ∈ U
      rw [ite_eq_right ha]
      exact hp
  have kc (a : B.carrier) (ha : a ∈ U) : ContinuousAt k a := by
    have eq : (id : B.carrier → B.carrier) =ᶠ[𝓝 a] k := by
      filter_upwards [ho.mem_nhds ha] with z hz
      exact (fixK z hz).symm
    exact (show ContinuousAt (id : B.carrier → B.carrier) a from
      continuous_id.continuousAt).congr eq
  let v : B.carrier → I → B.model := fun a t =>
    e p + t.val • (e (k a) - e p)
  let H : B.carrier → I → B.carrier := fun a t => e.symm (v a t)
  have inside (a : B.carrier) (t : I) : v a t ∈ e.target ∩ e.symm ⁻¹' W := by
    apply hball
    have hpa : e p ∈ Metric.ball (e b) r := hp.2
    have hka : e (k a) ∈ Metric.ball (e b) r := (hk a).2
    have eq : v a t = (1 - t.val) • e p + t.val • e (k a) := by
      simp only [v, smul_sub, sub_smul, one_smul]
      abel
    rw [eq]
    exact (convex_ball (e b) r) hpa hka (unitInterval.one_sub_nonneg t)
      (unitInterval.nonneg t) (sub_add_cancel _ _)
  have sm (a : B.carrier) : SmoothPathIn B (H a) := by
    refine ⟨PlaqueAtlas.chartLine (B := B) b p (k a), ?_, fun _ => rfl⟩
    intro t ht
    exact PlaqueAtlas.chartLine_smooth (B := B) b p (k a) (t := t)
      (inside a ⟨t, ht⟩).1
  refine ⟨H, sm, ?_, ?_, ?_, fun a t => (inside a t).2, ?_⟩
  · intro a
    change e.symm (e p + (0 : ℝ) • (e (k a) - e p)) = p
    rw [zero_smul, add_zero, e.left_inv hp.1]
  · intro a ha
    change e.symm (e p + (1 : ℝ) • (e (k a) - e p)) = a
    rw [one_smul, add_comm, sub_add_cancel, e.left_inv (hk a).1, fixK a ha]
  · intro t
    change e.symm (e p + t.val • (e (k p) - e p)) = p
    rw [fixK p hp, sub_self, smul_zero, add_zero, e.left_inv hp.1]
  · intro a ha t
    have ht : ContinuousAt (fun z : B.carrier × I => z.2.val) (a,t) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    have hp' : ContinuousAt (fun _ : B.carrier × I => e p) (a,t) :=
      continuousAt_const
    have hf : ContinuousAt (fun z : B.carrier × I => z.1) (a,t) :=
      continuous_fst.continuousAt
    have he : ContinuousAt (fun w => e (k w)) a :=
      Filter.Tendsto.comp (e.continuousAt (hk a).1) (kc a ha)
    have hka : ContinuousAt (fun z : B.carrier × I => e (k z.1)) (a,t) := by
      have hcomp := Filter.Tendsto.comp he hf
      exact hcomp
    have hv : ContinuousAt (fun z : B.carrier × I => v z.1 z.2) (a,t) :=
      hp'.add (ht.smul (hka.sub hp'))
    exact Filter.Tendsto.comp (e.symm.continuousAt (inside a t).1) hv

section Continuation

variable {X B Y : ComplexManifold.{u}} {f : X.carrier → B.carrier}

/-- Invert the pair consisting of the projection and a first integral
in the original manifold charts. Only a local homeomorphism is needed
for the continuation argument. -/
private theorem pairNeighborhood
    (hf : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,B.model) f)
    {q : X.carrier → Y.model} {O : Set X.carrier} {x : X.carrier}
    (ho : IsOpen O) (hx : x ∈ O)
    (hq : ∀ y ∈ O, MDifferentiableAt 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) q y)
    (bij : Function.Bijective
      ((mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,B.model) f x : X.model →L[ℂ] B.model).prod
       (mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) q x : X.model →L[ℂ] Y.model))) :
    ∃ e : OpenPartialHomeomorph X.carrier (B.carrier × Y.model),
      x ∈ e.source ∧ e.source ⊆ O ∧ ∀ y ∈ e.source, e y = (f y, q y) := by
  let _ : CompleteSpace X.model := FiniteDimensional.completeSpace ℂ X.model
  let _ : CompleteSpace (B.model × Y.model) :=
    FiniteDimensional.completeSpace ℂ (B.model × Y.model)
  let a := chartAt X.model x
  let b := chartAt B.model (f x)
  have ax : x ∈ a.source := mem_chart_source X.model x
  have bx : f x ∈ b.source := mem_chart_source B.model (f x)
  let W := O ∩ f ⁻¹' b.source
  have ow : IsOpen W := ho.inter (b.open_source.preimage hf.continuous)
  have xw : x ∈ W := ⟨hx, bx⟩
  let g : X.model → B.model × Y.model := fun z =>
    (b (f (a.symm z)), q (a.symm z))
  let d : X.model →L[ℂ] B.model := mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,B.model) f x
  let l : X.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) q x
  have du : HasFDerivWithinAt (fun z : X.model => b (f (a.symm z))) d
      (Set.range (id : X.model → X.model)) (a x) := (hf x).hasMFDerivAt.2
  have dv : HasFDerivWithinAt (fun z : X.model => q (a.symm z)) l
      (Set.range (id : X.model → X.model)) (a x) := (hq x hx).hasMFDerivAt.2
  rw [Set.range_id] at du dv
  have dg : HasFDerivAt g (d.prod l) (a x) :=
    (du.hasFDerivAt univ_mem).prodMk (dv.hasFDerivAt univ_mem)
  have ad : a.MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,X.model) :=
    mdifferentiable_chart _
  have bd : b.MDifferentiable 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) :=
    mdifferentiable_chart _
  have nearW : W ∈ 𝓝 (a.symm (a x)) := by
    rw [a.left_inv ax]
    exact ow.mem_nhds xw
  have pre : ∀ᶠ z in 𝓝 (a x), a.symm z ∈ W :=
    (a.symm.continuousAt (a.map_source ax)) nearW
  have regular : ∀ᶠ z in 𝓝 (a x), DifferentiableAt ℂ g z := by
    filter_upwards [a.open_target.mem_nhds (a.map_source ax), pre] with z hz hw
    have da : MDifferentiableAt 𝓘(ℂ,X.model) 𝓘(ℂ,X.model) a.symm z :=
      (ad.2 z hz).mdifferentiableAt (a.open_target.mem_nhds hz)
    have hb : f (a.symm z) ∈ b.source := hw.2
    have db := (bd.mdifferentiableAt hb).comp z ((hf (a.symm z)).comp z da)
    have dq := (hq (a.symm z) hw.1).comp z da
    exact (db.prodMk_space dq).differentiableAt
  let D : X.model ≃L[ℂ] (B.model × Y.model) :=
    (LinearEquiv.ofBijective (d.prod l).toLinearMap bij).toContinuousLinearEquiv
  have hD : (D : X.model →L[ℂ] (B.model × Y.model)) = d.prod l :=
    ContinuousLinearMap.ext fun _ => rfl
  have hs : HasStrictFDerivAt g (D : X.model →L[ℂ] (B.model × Y.model)) (a x) := by
    rw [hD]
    exact strictOfHolomorphic dg regular
  let T := hs.toOpenPartialHomeomorph g
  have ht : a x ∈ T.source := hs.mem_toOpenPartialHomeomorph_source
  let C := b.symm.prod (OpenPartialHomeomorph.refl Y.model)
  let e := ((a.trans T).trans C).restrOpen W ow
  have hc : T (a x) ∈ C.source := by
    change (b (f (a.symm (a x))), q (a.symm (a x))) ∈
      b.target ×ˢ (univ : Set Y.model)
    rw [a.left_inv ax]
    exact ⟨b.map_source bx, mem_univ _⟩
  refine ⟨e, ⟨⟨⟨ax, ht⟩, hc⟩, xw⟩, ?_, ?_⟩
  · intro y hy
    exact hy.2.1
  · intro y hy
    have hay : y ∈ a.source := hy.1.1.1
    have hby : f y ∈ b.source := hy.2.2
    change (b.symm (b (f (a.symm (a y)))), q (a.symm (a y))) = (f y, q y)
    rw [a.left_inv hay, b.left_inv hby]

/-- Local coordinates obtained from first integrals. The real transverse
derivative annihilates every lifted base vector. This intermediate
property is derived from curvature below. -/
def IntegralBoxes (Y : ComplexManifold.{u})
    (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x) :
    Prop :=
  ∀ a : X.carrier, ∃ e : OpenPartialHomeomorph X.carrier (B.carrier × Y.model),
    a ∈ e.source ∧
    (∀ x ∈ e.source, (e x).1 = f x) ∧
    ∃ q : X.carrier → Y.model, (∀ x ∈ e.source, (e x).2 = q x) ∧
      ∀ x ∈ e.source, ∃ L : X.model →L[ℝ] Y.model,
        HasMFDerivAt 𝓘(ℝ,X.model) 𝓘(ℝ,Y.model) q x L ∧
        ∀ v : B.model, L (((split x).val.toContinuousLinearMap.restrictScalars ℝ) v) = 0

variable {split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x}

/-- Unpack smooth completeness with all times in the closed interval.
The derivative of the lift is the splitting applied to the derivative
of the base path. -/
private theorem existsOdeCurve
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    {γ : I → B.carrier} (sm : SmoothPathIn B γ) (x : X.carrier) (hx : f x = γ 0) :
    ∃ c : ℝ → X.carrier, c 0 = x ∧
      (∀ r : I, f (c r.val) = γ r) ∧
      ∀ t ∈ unitInterval,
        HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,X.model) c unitInterval t
          (((split (c t)).val.toContinuousLinearMap.restrictScalars ℝ).comp
            (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B.model) (Classical.choose sm) t)) := by
  obtain ⟨c, hi, hc⟩ := complete (Classical.choose sm) (Classical.choose_spec sm).1 x
    (hx.trans ((Classical.choose_spec sm).2 0).symm)
  exact ⟨c, hi, fun r => (hc r.val r.property).1.trans ((Classical.choose_spec sm).2 r),
    fun t ht => (hc t ht).2⟩

private def odeLift
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    {γ : I → B.carrier} (sm : SmoothPathIn B γ) (x : X.carrier) (hx : f x = γ 0)
    (r : I) : X.carrier :=
  Classical.choose (existsOdeCurve complete sm x hx) r.val

/-- The time-one value of a horizontal solution, as a map of the actual
fibers of the original projection. -/
def parallelTransport
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    {s t : B.carrier} (γ : Path s t) (sm : SmoothPathIn B γ) :
    {x : X.carrier // f x = s} → {x : X.carrier // f x = t} :=
  fun x =>
    let hx := x.property.trans γ.source.symm
    ⟨odeLift complete sm x.val hx 1,
      ((Classical.choose_spec (existsOdeCurve complete sm x.val hx)).2.1 1).trans γ.target⟩

namespace IntegralBoxes

variable (D : IntegralBoxes (X := X) (B := B) (f := f) Y split)

private def box (a : X.carrier) : OpenPartialHomeomorph X.carrier (B.carrier × Y.model) :=
  Classical.choose (D a)

private theorem mem_box (a : X.carrier) : a ∈ (D.box a).source :=
  (Classical.choose_spec (D a)).1

private theorem baseCoord (a x : X.carrier) (hx : x ∈ (D.box a).source) :
    (D.box a x).1 = f x :=
  (Classical.choose_spec (D a)).2.1 x hx

private def sheet (a x : X.carrier) (s : B.carrier) : X.carrier :=
  (D.box a).symm (s, (D.box a x).2)

private def plaque (x : X.carrier) : B.carrier → X.carrier := D.sheet x x

private theorem targetAt {a x : X.carrier} (hx : x ∈ (D.box a).source) :
    (f x, (D.box a x).2) ∈ (D.box a).target := by
  rw [← D.baseCoord a x hx]
  exact (D.box a).map_source hx

private theorem targetNear {a x : X.carrier} (hx : x ∈ (D.box a).source) :
    ∀ᶠ s in 𝓝 (f x), (s, (D.box a x).2) ∈ (D.box a).target := by
  have hc : ContinuousAt (fun s : B.carrier => (s, (D.box a x).2)) (f x) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact hc ((D.box a).open_target.mem_nhds (D.targetAt hx))

private theorem throughBox {a x : X.carrier} (hx : x ∈ (D.box a).source) :
    D.sheet a x (f x) = x := by
  unfold sheet
  rw [← D.baseCoord a x hx]
  exact (D.box a).left_inv hx

private theorem through (x : X.carrier) : D.plaque x (f x) = x :=
  D.throughBox (D.mem_box x)

private theorem sheetContinuous (a x : X.carrier) {s : B.carrier}
    (hs : (s, (D.box a x).2) ∈ (D.box a).target) : ContinuousAt (D.sheet a x) s := by
  have hc : ContinuousAt (fun z : B.carrier => (z, (D.box a x).2)) s :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact Filter.Tendsto.comp ((D.box a).symm.continuousAt hs) hc

private def HorizontalAt {T : Type*} [TopologicalSpace T]
    (γ : T → B.carrier) (l : T → X.carrier) (t : T) : Prop :=
  f (l t) = γ t ∧ l =ᶠ[𝓝 t] (fun r => D.plaque (l t) (γ r))

private theorem continuousLift {γ : I → B.carrier} {l : I → X.carrier} {t : I}
    (hg : Continuous γ) (hl : D.HorizontalAt γ l t) : ContinuousAt l t := by
  have hp : ContinuousAt (D.plaque (l t)) (f (l t)) :=
    D.sheetContinuous (l t) (l t) (D.targetAt (D.mem_box (l t)))
  rw [hl.1] at hp
  have hγ : ContinuousAt γ t := hg.continuousAt
  have hc : ContinuousAt (fun r => D.plaque (l t) (γ r)) t :=
    Filter.Tendsto.comp hp hγ
  exact hc.congr hl.2.symm

private theorem compLift {γ : I → B.carrier} {psec : B.carrier → X.carrier} {t : I}
    (hg : Continuous γ) (hs : D.HorizontalAt id psec (γ t)) :
    D.HorizontalAt γ (fun r => psec (γ r)) t := by
  have ht : ContinuousAt γ t := hg.continuousAt
  have he : ∀ᶠ z in 𝓝 (γ t), psec z = D.plaque (psec (γ t)) z := hs.2
  exact ⟨hs.1, Filter.Tendsto.eventually ht he⟩

private theorem congrLift {γ : I → B.carrier} {l m : I → X.carrier} {t : I}
    (hl : D.HorizontalAt γ l t) (he : ∀ᶠ z in 𝓝 t, m z = l z) :
    D.HorizontalAt γ m t := by
  have ht : m t = l t := he.self_of_nhds
  refine ⟨(congrArg f ht).trans hl.1, ?_⟩
  filter_upwards [he, hl.2] with r hr hr'
  exact hr.trans (hr'.trans (congrArg (fun x => D.plaque x (γ r)) ht.symm))

/-- The transverse first integral of a horizontal solution has zero
real derivative. The mean value bound gives a fixed transverse
coordinate locally, including at the endpoints of the interval. -/
private theorem inBox {γ : I → B.carrier}
    (c : ℝ → X.carrier) (over : ∀ r : I, f (c r.val) = γ r)
    (v : ℝ → ℝ →L[ℝ] B.model)
    (ode : ∀ t ∈ unitInterval,
      HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,X.model) c unitInterval t
        (((split (c t)).val.toContinuousLinearMap.restrictScalars ℝ).comp (v t)))
    (a : X.carrier) (t : I) (ht : c t.val ∈ (D.box a).source) :
    ∀ᶠ r in 𝓝 t, c r.val = D.sheet a (c t.val) (γ r) := by
  obtain ⟨q, hq, dq⟩ := (Classical.choose_spec (D a)).2.2
  have cont : ContinuousWithinAt c unitInterval t.val := (ode t.val t.property).1
  have near : ∀ᶠ z in 𝓝[unitInterval] t.val, c z ∈ (D.box a).source :=
    cont ((D.box a).open_source.mem_nhds ht)
  have near' : {z : ℝ | z ∈ unitInterval → c z ∈ (D.box a).source} ∈ 𝓝 t.val :=
    eventually_nhdsWithin_iff.mp near
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp near'
  let J : Set ℝ := unitInterval ∩ Metric.ball t.val ε
  have sub (z : ℝ) (hz : z ∈ J) : c z ∈ (D.box a).source := by
    have himp : z ∈ unitInterval → c z ∈ (D.box a).source := hball hz.2
    exact himp hz.1
  have hi : Convex ℝ unitInterval := convex_Icc _ _
  have cv : Convex ℝ J := hi.inter (convex_ball t.val ε)
  have htJ : t.val ∈ J := ⟨t.property, Metric.mem_ball_self hε⟩
  have dz (z : ℝ) (hz : z ∈ J) :
      HasFDerivWithinAt (q ∘ c) (0 : ℝ →L[ℝ] Y.model) J z := by
    obtain ⟨L, hL, hann⟩ := dq (c z) (sub z hz)
    have dh : HasMFDerivAt 𝓘(ℝ,X.model) 𝓘(ℝ,Y.model) q (c z) L := hL
    have hd : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Y.model)
        (q ∘ c) unitInterval z 0 := by
      apply (dh.comp_hasMFDerivWithinAt z (ode z hz.1)).congr_mfderiv
      apply ContinuousLinearMap.ext
      intro w
      exact hann (v z w)
    have d0 : HasFDerivWithinAt (q ∘ c) (0 : ℝ →L[ℝ] Y.model) unitInterval z :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hd
    exact d0.mono (show J ⊆ unitInterval from fun _ h => h.1)
  have hval : ContinuousAt (fun r : I => r.val) t := continuous_subtype_val.continuousAt
  have nr : ∀ᶠ r in 𝓝 t, r.val ∈ Metric.ball t.val ε :=
    hval (Metric.ball_mem_nhds t.val hε)
  filter_upwards [nr] with r hr
  have hrJ : r.val ∈ J := ⟨r.property, hr⟩
  have bound := cv.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0)
    dz (fun _ _ => by simp) htJ hrJ
  have eq : q (c r.val) = q (c t.val) := by
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (by simpa only [zero_mul, Function.comp_apply] using bound)
  have htq : (D.box a (c t.val)).2 = q (c t.val) := hq _ ht
  have hrq : (D.box a (c r.val)).2 = q (c r.val) := hq _ (sub r.val hrJ)
  change c r.val = (D.box a).symm (γ r, (D.box a (c t.val)).2)
  rw [htq, ← eq, ← hrq, ← over r, ← D.baseCoord a (c r.val) (sub r.val hrJ)]
  exact ((D.box a).left_inv (sub r.val hrJ)).symm

private theorem odeInBox
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    {γ : I → B.carrier} (sm : SmoothPathIn B γ) (x : X.carrier) (hx : f x = γ 0)
    (a : X.carrier) (t : I) (ht : odeLift complete sm x hx t ∈ (D.box a).source) :
    ∀ᶠ r in 𝓝 t, odeLift complete sm x hx r =
      D.sheet a (odeLift complete sm x hx t) (γ r) := by
  have hc := Classical.choose_spec (existsOdeCurve complete sm x hx)
  exact D.inBox (γ := γ) (Classical.choose (existsOdeCurve complete sm x hx)) hc.2.1
    (fun z => mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,B.model) (Classical.choose sm) z)
    hc.2.2 a t ht

private theorem odeHorizontal
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    {γ : I → B.carrier} (sm : SmoothPathIn B γ) (x : X.carrier) (hx : f x = γ 0) :
    odeLift complete sm x hx 0 = x ∧
      ∀ t, D.HorizontalAt γ (odeLift complete sm x hx) t := by
  have hc := Classical.choose_spec (existsOdeCurve complete sm x hx)
  refine ⟨hc.1, ?_⟩
  intro t
  exact ⟨hc.2.1 t, D.odeInBox complete sm x hx (odeLift complete sm x hx t) t
    (D.mem_box _)⟩

variable [T2Space X.carrier]

private theorem follows
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    {γ : I → B.carrier} (sm : SmoothPathIn B γ) (x : X.carrier) (hx : f x = γ 0)
    (a : X.carrier) (ha : x ∈ (D.box a).source)
    (inside : ∀ r, (γ r, (D.box a x).2) ∈ (D.box a).target) :
    odeLift complete sm x hx 1 = D.sheet a x (γ 1) := by
  let l := odeLift complete sm x hx
  let m : I → X.carrier := fun r => D.sheet a x (γ r)
  have hg := smoothContinuous sm
  have hl := D.odeHorizontal complete sm x hx
  have init : l 0 = m 0 := by
    change l 0 = D.sheet a x (γ 0)
    rw [← hx, D.throughBox ha]
    exact hl.1
  refine agreeOnInterval (l := l) (m := m) isPreconnected_univ ?_ ?_ ?_
    (mem_univ (0 : I)) (mem_univ (1 : I)) init
  · intro z _
    exact D.continuousLift hg (hl.2 z)
  · intro z _
    have hγ : ContinuousAt γ z := hg.continuousAt
    have hcomp := Filter.Tendsto.comp (D.sheetContinuous a x (inside z)) hγ
    exact hcomp
  · intro z _ eq
    have ez : l z = (D.box a).symm (γ z, (D.box a x).2) := eq
    have hsrc : l z ∈ (D.box a).source := by
      rw [ez]
      exact (D.box a).symm.map_source (inside z)
    have e : D.box a (l z) = (γ z, (D.box a x).2) :=
      (congrArg (fun y => D.box a y) ez).trans ((D.box a).right_inv (inside z))
    have he : ∀ᶠ r in 𝓝 z, l r = D.sheet a (l z) (γ r) :=
      D.odeInBox complete sm x hx a z hsrc
    filter_upwards [he] with r hr
    change l r = D.sheet a x (γ r)
    rw [hr]
    unfold sheet
    rw [e]

/-- A short smooth segment has a common horizontal solution in any
two boxes containing its initial point. Their plaque germs coincide. -/
private theorem sameGerm
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    (a x : X.carrier) (ha : x ∈ (D.box a).source) :
    ∀ᶠ s in 𝓝 (f x), D.plaque x s = D.sheet a x s := by
  let W := {s : B.carrier |
    (s, (D.box x x).2) ∈ (D.box x).target ∧
    (s, (D.box a x).2) ∈ (D.box a).target}
  have hw : W ∈ 𝓝 (f x) :=
    (D.targetNear (D.mem_box x)).and (D.targetNear ha)
  obtain ⟨U, ho, hu, hU⟩ := radial B (f x) hw
  obtain ⟨H, sm, h₀, h₁, _, hin, _⟩ := hU (f x) hu
  filter_upwards [ho.mem_nhds hu] with s hs
  have start : f x = H s 0 := (h₀ s).symm
  have hp := D.follows complete (sm s) x start x (D.mem_box x)
    (fun r => (hin s r).1)
  have hq := D.follows complete (sm s) x start a ha (fun r => (hin s r).2)
  rw [← h₁ s hs]
  exact hp.symm.trans hq

private theorem nearbyPlaque
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    (x : X.carrier) :
    ∀ᶠ s in 𝓝 (f x), D.HorizontalAt id (D.plaque x) s := by
  filter_upwards [D.targetNear (D.mem_box x)] with s hs
  have hsrc : D.plaque x s ∈ (D.box x).source := (D.box x).symm.map_source hs
  have e : D.box x (D.plaque x s) = (s, (D.box x x).2) :=
    (D.box x).right_inv hs
  have hp : f (D.plaque x s) = s :=
    (D.baseCoord x _ hsrc).symm.trans (congrArg Prod.fst e)
  have h := D.sameGerm complete x (D.plaque x s) hsrc
  rw [hp] at h
  refine ⟨hp, ?_⟩
  filter_upwards [h] with r hr
  have h' : D.sheet x (D.plaque x s) r = D.plaque x r := by
    change (D.box x).symm (r, (D.box x (D.plaque x s)).2) =
      (D.box x).symm (r, (D.box x x).2)
    rw [e]
  exact (hr.trans h').symm

private theorem sameLift {γ : I → B.carrier} {l m : I → X.carrier} {J : Set I}
    (hg : Continuous γ) (hJ : IsPreconnected J)
    (hl : ∀ r ∈ J, D.HorizontalAt γ l r)
    (hm : ∀ r ∈ J, D.HorizontalAt γ m r)
    {a b : I} (ha : a ∈ J) (hb : b ∈ J) (he : l a = m a) : l b = m b := by
  refine agreeOnInterval (l := l) (m := m) hJ
    (fun r hr => D.continuousLift hg (hl r hr))
    (fun r hr => D.continuousLift hg (hm r hr)) ?_ ha hb he
  intro t ht h
  filter_upwards [(hl t ht).2, (hm t ht).2] with r h₁ h₂
  exact h₁.trans ((congrArg (fun x => D.plaque x (γ r)) h).trans h₂.symm)

/-- Propagate local agreement with a plaque through a continuous
family of base paths having a common initial lift. -/
private theorem variation
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    {Z : Type*} [TopologicalSpace Z]
    (H : Z → I → B.carrier) (L : Z → I → X.carrier)
    (hH : ∀ b, Continuous (H b))
    (hL : ∀ b r, D.HorizontalAt (H b) (L b) r)
    {x : X.carrier} (h₀ : ∀ b, L b 0 = x) (a : Z)
    (joint : ∀ t, ContinuousAt (fun p : Z × I => H p.1 p.2) (a,t)) :
    ∀ᶠ b in 𝓝 a, L b 1 = D.plaque (L a 1) (H b 1) := by
  let good : I → Prop := fun t =>
    ∀ᶠ b in 𝓝 a, L b t = D.plaque (L a t) (H b t)
  have start : good 0 := by
    refine Filter.Eventually.of_forall ?_
    intro b
    rw [← (hL b 0).1, h₀ b, h₀ a, D.through]
  refine propagate (P := good) isPreconnected_univ ?_
    (mem_univ (0 : I)) (mem_univ (1 : I)) start
  intro t _
  let psec := D.plaque (L a t)
  let W := {s : B.carrier | D.HorizontalAt id psec s}
  have hw : W ∈ 𝓝 (H a t) := by
    rw [← (hL a t).1]
    exact D.nearbyPlaque complete (L a t)
  have hn : (fun p : Z × I => H p.1 p.2) ⁻¹' W ∈ 𝓝 (a,t) := joint t hw
  obtain ⟨U, hu, V, hv, huv⟩ := mem_nhds_prod_iff.mp hn
  have inside (b : Z) (hb : b ∈ U) (w : I) (hw' : w ∈ V) :
      D.HorizontalAt id psec (H b w) :=
    huv (show (b,w) ∈ U ×ˢ V from ⟨hb, hw'⟩)
  filter_upwards [nearbyIntervals hv, (hL a t).2] with r hr hnear
  let J := Icc (min t r) (max t r)
  have htJ : t ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hrJ : r ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  have conn : IsPreconnected J := isPreconnected_Icc
  have hsr := inside a (mem_of_mem_nhds hu) r (hr hrJ)
  have hcol : ContinuousAt (fun b => H b r) a := by
    have hp : ContinuousAt (fun b : Z => (b,r)) a :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact Filter.Tendsto.comp (joint r) hp
  have here : L a r = psec (H a r) := hnear
  have germ : ∀ᶠ b in 𝓝 a, psec (H b r) = D.plaque (L a r) (H b r) := by
    rw [here]
    have e : ∀ᶠ z in 𝓝 (H a r), psec z = D.plaque (psec (H a r)) z := hsr.2
    exact Filter.Tendsto.eventually hcol e
  have moveEq (b : Z) (hb : b ∈ U) :
      L b r = psec (H b r) ↔ L b t = psec (H b t) := by
    have hl : ∀ z ∈ J, D.HorizontalAt (H b) (L b) z := fun z _ => hL b z
    have hs : ∀ z ∈ J, D.HorizontalAt (H b) (fun w => psec (H b w)) z :=
      fun z hz => D.compLift (psec := psec) (t := z) (hH b) (inside b hb z (hr hz))
    exact ⟨D.sameLift (hH b) conn hl hs hrJ htJ,
      D.sameLift (hH b) conn hl hs htJ hrJ⟩
  change (∀ᶠ b in 𝓝 a, L b r = D.plaque (L a r) (H b r)) ↔
    (∀ᶠ b in 𝓝 a, L b t = psec (H b t))
  constructor
  · intro h
    filter_upwards [hu, h, germ] with b hb e e'
    exact (moveEq b hb).mp (e.trans e'.symm)
  · intro h
    filter_upwards [hu, h, germ] with b hb e e'
    exact ((moveEq b hb).mpr e).trans e'

/-- Completeness on radial segments gives sections through every point
over a common base neighborhood. -/
private theorem sections
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    (b : B.carrier) :
    ∃ U ∈ 𝓝 b, ∀ x : X.carrier, f x ∈ U →
      ∃ psec : B.carrier → X.carrier, psec (f x) = x ∧
        ∀ a ∈ U, D.HorizontalAt id psec a := by
  obtain ⟨U, ho, hb, hU⟩ := radial B b (W := univ) univ_mem
  refine ⟨U, ho.mem_nhds hb, ?_⟩
  intro x hx
  obtain ⟨H, sm, h₀, h₁, hx', _, joint⟩ := hU (f x) hx
  let L : B.carrier → I → X.carrier := fun a => odeLift complete (sm a) x (h₀ a).symm
  have paths (a : B.carrier) : Continuous (H a) := smoothContinuous (sm a)
  have start (a : B.carrier) : L a 0 = x :=
    (D.odeHorizontal complete (sm a) x (h₀ a).symm).1
  have lifts (a : B.carrier) (t : I) : D.HorizontalAt (H a) (L a) t :=
    (D.odeHorizontal complete (sm a) x (h₀ a).symm).2 t
  refine ⟨fun a => L a 1, ?_, ?_⟩
  · have fixed (t : I) : D.HorizontalAt (H (f x)) (fun _ => x) t := by
      refine ⟨(hx' t).symm, Filter.Eventually.of_forall ?_⟩
      intro z
      change x = D.plaque x (H (f x) z)
      rw [hx', D.through]
    exact D.sameLift (l := L (f x)) (m := fun _ => x)
      (paths (f x)) isPreconnected_univ (fun t _ => lifts (f x) t)
      (fun t _ => fixed t) (mem_univ (0 : I)) (mem_univ (1 : I)) (start (f x))
  · intro a ha
    refine ⟨(lifts a 1).1.trans (h₁ a ha), ?_⟩
    filter_upwards [ho.mem_nhds ha,
      D.variation complete H L paths lifts start a (joint a ha)] with z hz he
    exact he.trans (congrArg (D.plaque (L a 1)) (h₁ z hz))

/-- Continue a lift across coordinate neighborhoods. The times reached
form a relatively open and closed subset of the interval. -/
private theorem liftContinuous
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    (γ : I → B.carrier) (hg : Continuous γ) (x : X.carrier) (hx : f x = γ 0) :
    ∃ l : I → X.carrier, l 0 = x ∧ ∀ r, D.HorizontalAt γ l r := by
  let good : I → Prop := fun t => ∃ l : I → X.carrier,
    l 0 = x ∧ ∀ r, r ≤ t → D.HorizontalAt γ l r
  have hfirst : good 0 := by
    refine ⟨fun r => D.plaque x (γ r), ?_, ?_⟩
    · exact (congrArg (D.plaque x) hx.symm).trans (D.through x)
    · intro r hr
      have eq : r = 0 := le_antisymm hr r.property.1
      subst r
      refine D.compLift (psec := D.plaque x) (t := 0) hg ?_
      rw [← hx]
      exact (D.nearbyPlaque complete x).self_of_nhds
  have down {a b : I} (hab : a ≤ b) : good b → good a := by
    rintro ⟨l, h₀, hl⟩
    exact ⟨l, h₀, fun r hr => hl r (hr.trans hab)⟩
  have extend {U : Set B.carrier}
      (hs : ∀ y : X.carrier, f y ∈ U →
        ∃ psec : B.carrier → X.carrier, psec (f y) = y ∧
          ∀ z ∈ U, D.HorizontalAt id psec z)
      {a b : I} (hab : a ≤ b) (hsub : Icc a b ⊆ γ ⁻¹' U) : good a → good b := by
    rintro ⟨l, h₀, hl⟩
    have ha := hl a le_rfl
    have mem : f (l a) ∈ U := by
      rw [ha.1]
      exact hsub (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    obtain ⟨psec, hs₀, hsec⟩ := hs (l a) mem
    rw [ha.1] at hs₀
    have follow (r : I) (hr : r ∈ Icc a b) :
        D.HorizontalAt γ (fun z => psec (γ z)) r :=
      D.compLift (psec := psec) (t := r) hg (hsec (γ r) (hsub hr))
    have glue : ∀ᶠ r in 𝓝 a, l r = psec (γ r) := by
      filter_upwards [ha.2, (follow a ⟨le_rfl, hab⟩).2] with r hr hr'
      change psec (γ r) = D.plaque (psec (γ a)) (γ r) at hr'
      rw [hs₀] at hr'
      exact hr.trans hr'.symm
    let m : I → X.carrier := fun z => if z ≤ a then l z else psec (γ z)
    refine ⟨m, ?_, ?_⟩
    · have h0a : (0 : I) ≤ a := a.property.1
      exact (show m 0 = l 0 from ite_eq_left h0a).trans h₀
    · intro r hr
      rcases lt_trichotomy r a with h | h | h
      · refine D.congrLift (hl r h.le) ?_
        filter_upwards [Iio_mem_nhds h] with z hz
        exact ite_eq_left (le_of_lt (show z < a from hz))
      · subst r
        refine D.congrLift ha ?_
        filter_upwards [glue] with z hz
        change (if z ≤ a then l z else psec (γ z)) = l z
        split
        · rfl
        · exact hz.symm
      · refine D.congrLift (follow r ⟨h.le, hr⟩) ?_
        filter_upwards [Ioi_mem_nhds h] with z hz
        exact ite_eq_right (not_le_of_gt (show a < z from hz))
  have last : good 1 := by
    refine propagate (P := good) isPreconnected_univ ?_
      (mem_univ (0 : I)) (mem_univ (1 : I)) hfirst
    intro t _
    obtain ⟨U, hu, hs⟩ := D.sections complete (γ t)
    have pre : γ ⁻¹' U ∈ 𝓝 t := (show ContinuousAt γ t from hg.continuousAt) hu
    filter_upwards [nearbyIntervals pre] with r hr
    rcases le_total t r with h | h
    · rw [min_eq_left h, max_eq_right h] at hr
      exact ⟨down h, extend hs h hr⟩
    · rw [min_eq_right h, max_eq_left h] at hr
      exact ⟨extend hs h hr, down h⟩
  obtain ⟨l, h₀, hl⟩ := last
  exact ⟨l, h₀, fun r => hl r r.property.2⟩

/-- The endpoint path lies locally in one plaque over the fixed final
base point. Each such intersection is a singleton. Connectedness of
the parameter interval therefore identifies the two endpoints. -/
private theorem endpoints
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) split)
    {s t : B.carrier} {γ δ : Path s t}
    (hom : γ.Homotopic δ) (x : X.carrier) (hx : f x = s) {l m : I → X.carrier}
    (hl : l 0 = x ∧ ∀ r, D.HorizontalAt γ l r)
    (hm : m 0 = x ∧ ∀ r, D.HorizontalAt δ m r) : l 1 = m 1 := by
  obtain ⟨F⟩ := hom
  let H : I → I → B.carrier := fun a r => F (a,r)
  have hc : Continuous (fun p : I × I => H p.1 p.2) := F.continuous
  have paths (a : I) : Continuous (H a) := by
    have hp : Continuous (fun r : I => (a,r)) := continuous_const.prodMk continuous_id
    exact hc.comp hp
  have src (a : I) : H a 0 = s := by simp [H]
  have tgt (a : I) : H a 1 = t := by simp [H]
  have H₀ : H 0 = (γ : I → B.carrier) := by
    funext r
    simp [H]
  have H₁ : H 1 = (δ : I → B.carrier) := by
    funext r
    simp [H]
  have ex (a : I) := D.liftContinuous complete (H a) (paths a) x (hx.trans (src a).symm)
  let L : I → I → X.carrier := fun a => Classical.choose (ex a)
  have start (a : I) : L a 0 = x := (Classical.choose_spec (ex a)).1
  have lifts (a r : I) : D.HorizontalAt (H a) (L a) r :=
    (Classical.choose_spec (ex a)).2 r
  have fixed (a : I) : ∀ᶠ b in 𝓝 a, L b 1 = L a 1 := by
    filter_upwards [D.variation complete H L paths lifts start a
      (fun _ => hc.continuousAt)] with b hb
    have e : H b 1 = f (L a 1) :=
      (tgt b).trans ((lifts a 1).1.trans (tgt a)).symm
    exact hb.trans ((congrArg (D.plaque (L a 1)) e).trans (D.through _))
  have eq : L 0 1 = L 1 1 := by
    refine propagate (P := fun a => L 0 1 = L a 1) isPreconnected_univ ?_
      (mem_univ (0 : I)) (mem_univ (1 : I)) rfl
    intro a _
    filter_upwards [fixed a] with b hb
    exact ⟨fun h => h.trans hb, fun h => h.trans hb.symm⟩
  have left : ∀ r, D.HorizontalAt γ (L 0) r := by
    have h := lifts 0
    rw [H₀] at h
    exact h
  have right : ∀ r, D.HorizontalAt δ (L 1) r := by
    have h := lifts 1
    rw [H₁] at h
    exact h
  have e₀ : l 1 = L 0 1 :=
    D.sameLift (l := l) (m := L 0) γ.continuous isPreconnected_univ
      (fun r _ => hl.2 r) (fun r _ => left r)
      (mem_univ (0 : I)) (mem_univ (1 : I)) (hl.1.trans (start 0).symm)
  have e₁ : m 1 = L 1 1 :=
    D.sameLift (l := m) (m := L 1) δ.continuous isPreconnected_univ
      (fun r _ => hm.2 r) (fun r _ => right r)
      (mem_univ (0 : I)) (mem_univ (1 : I)) (hm.1.trans (start 1).symm)
  exact e₀.trans (eq.trans e₁.symm)

end IntegralBoxes
end Continuation

section Curvature

variable {X B Y : ComplexManifold.{0}} {f : X.carrier → B.carrier}
  {κ ι : Type} {U : CoverDolbeault.OpenCover X.carrier ι}

/-- Frobenius applied to the holomorphic splitting of the original
bundle. The right inverse identity for the projection differential and
the kernel identity for the first integral make the paired derivative
bijective. Restricting the latter differential to real scalars gives
the transverse derivative used in the lifting argument. -/
private theorem boxesOfCurvature
    (A : HolomorphicProductCover (E := X.model) (B := B.model) (V := Y.model)
      f Y.carrier κ)
    (k : AdaptedFrames.Atlas (E := X.model) (B := B.model) f U Y.model)
    (conn : k.HolomorphicLift)
    (inverseHol : ∀ i (z : U.U i),
      MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model)
        (k.chart i).symm (k.chart i z.val))
    (flat : FlatInAdaptedCharts (X := X) (B := B) k conn) :
    IntegralBoxes (X := X) (B := B) (f := f) Y conn.val := by
  let _ : ProperSpace Y.model := FiniteDimensional.proper ℂ Y.model
  have hf : MDifferentiable 𝓘(ℂ,X.model) 𝓘(ℂ,B.model) f := by
    intro y
    obtain ⟨i, hi⟩ := A.covers (f y)
    have hy : y ∈ (A.triv i).source := by
      rw [A.source i]
      exact hi
    have p : MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model))
        𝓘(ℂ,B.model) Prod.fst (A.triv i y) := mdifferentiableAt_fst
    have eq : f =ᶠ[𝓝 y] (Prod.fst ∘ A.triv i) := by
      filter_upwards [(A.triv i).open_source.mem_nhds hy] with z hz
      exact (A.first i z hz).symm
    exact (p.comp y ((A.holomorphic i).mdifferentiableAt hy)).congr_of_eventuallyEq eq
  intro x
  obtain ⟨F⟩ := flat_firstIntegral (X := X) (B := B) k conn inverseHol flat x
  let q : X.carrier → Y.model := F.label
  have hq : ∀ y ∈ F.domain,
      MDifferentiableAt 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) q y := F.holomorphic
  let d : X.model →L[ℂ] B.model := mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,B.model) f x
  let l : X.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) q x
  let s : B.model →ₗ[ℂ] X.model := (conn.val x).val
  have right (v : B.model) : d (s v) = v := by
    have h := (conn.val x).property
    first
    | exact h v
    | exact DFunLike.congr_fun h v
    | exact congrFun h v
    | have h' : d.toLinearMap.comp s = LinearMap.id := h
      exact DFunLike.congr_fun h' v
  have ker : LinearMap.ker l.toLinearMap = LinearMap.range s := F.kernel x F.center
  have onto : Function.Surjective l := F.onto
  have ann (v : B.model) : l (s v) = 0 := by
    have hv : s v ∈ LinearMap.ker l.toLinearMap := by
      rw [ker]
      exact LinearMap.mem_range_self s v
    exact LinearMap.mem_ker.mp hv
  have bij : Function.Bijective (d.prod l) := by
    constructor
    · intro u v huv
      have hd : d u = d v := congrArg Prod.fst huv
      have hl : l u = l v := congrArg Prod.snd huv
      have hm : u - v ∈ LinearMap.ker l.toLinearMap := by
        apply LinearMap.mem_ker.mpr
        change l (u - v) = 0
        rw [map_sub, hl, sub_self]
      rw [ker] at hm
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hm
      have hw0 : w = 0 := by
        calc
          w = d (s w) := (right w).symm
          _ = 0 := by rw [hw, map_sub, hd, sub_self]
      apply sub_eq_zero.mp
      rw [← hw, hw0, map_zero]
    · rintro ⟨b, z⟩
      obtain ⟨w, hw⟩ := onto z
      refine ⟨s (b - d w) + w, Prod.ext ?_ ?_⟩
      · change d (s (b - d w) + w) = b
        rw [map_add, right, sub_add_cancel]
      · change l (s (b - d w) + w) = z
        rw [map_add, ann, zero_add, hw]
  obtain ⟨e, he, sub, eq⟩ := pairNeighborhood (X := X) (B := B) (Y := Y)
    (f := f) (q := q) (x := x) hf F.open_domain F.center hq bij
  refine ⟨e, he, fun y hy => congrArg Prod.fst (eq y hy),
    q, fun y hy => congrArg Prod.snd (eq y hy), ?_⟩
  intro y hy
  let M : X.model →L[ℂ] Y.model := mfderiv 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) q y
  have dy := hq y (sub hy)
  refine ⟨M.restrictScalars ℝ, ?_, ?_⟩
  · have raw : HasFDerivWithinAt
        (fun z : X.model => q ((chartAt X.model y).symm z)) M
        (Set.range (id : X.model → X.model)) (chartAt X.model y y) :=
      dy.hasMFDerivAt.2
    have realRaw : HasFDerivWithinAt
        (fun z : X.model => q ((chartAt X.model y).symm z)) (M.restrictScalars ℝ)
        (Set.range (id : X.model → X.model)) (chartAt X.model y y) := by
      rw [Set.range_id] at raw
      exact ((raw.hasFDerivAt univ_mem).restrictScalars ℝ).hasFDerivWithinAt
    exact ⟨dy.continuousAt, realRaw⟩
  · intro v
    have ky : LinearMap.ker M.toLinearMap = LinearMap.range (conn.val y).val :=
      F.kernel y (sub hy)
    have hm : (conn.val y).val v ∈ LinearMap.ker M.toLinearMap := by
      rw [ky]
      exact LinearMap.mem_range_self _ v
    change M.toLinearMap ((conn.val y).val v) = 0
    exact LinearMap.mem_ker.mp hm

/-- Li–Sheng, Lemma 3.17. The Hausdorff condition is the usual manifold
convention. The target equality in the bundle data ensures that every
product chart covers the whole model fiber. Inverse holomorphicity is
part of the adapted coordinate data for the holomorphic connection.
For constant coordinate directions the base bracket vanishes, so the
bracket of their horizontal lifts is precisely the curvature tested here.
The path homotopy fixes both endpoints. The conclusion is equality of
the parallel transport maps on the actual fibers of f. -/
theorem lemma317_transport_eq [T2Space X.carrier]
    (bundle : {A : HolomorphicProductCover (E := X.model) (B := B.model)
        (V := Y.model) f Y.carrier κ //
      ∀ j, (A.triv j).target = (A.opens j : Set B.carrier) ×ˢ (Set.univ : Set Y.carrier)})
    (k : AdaptedFrames.Atlas (E := X.model) (B := B.model) f U Y.model)
    (inverseHol : ∀ i (z : U.U i),
      MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,X.model)
        (k.chart i).symm (k.chart i z.val))
    (conn : k.HolomorphicLift)
    (curvature : ∀ i q, q ∈ (k.chart i).target → ∀ v w : B.model,
      VectorField.lieBracket ℂ (coordinateHorizontal (X := X) (B := B) k conn i v)
        (coordinateHorizontal (X := X) (B := B) k conn i w) q = 0)
    (complete : PlaqueAtlas.SmoothComplete (X := X) (B := B) (f := f) conn.val)
    {s t : B.carrier} (γ₀ γ₁ : Path s t)
    (sm₀ : SmoothPathIn B γ₀) (sm₁ : SmoothPathIn B γ₁)
    (hom : γ₀.Homotopic γ₁) :
    parallelTransport complete γ₀ sm₀ = parallelTransport complete γ₁ sm₁ := by
  have flat : FlatInAdaptedCharts (X := X) (B := B) k conn :=
    (flatInAdaptedCharts_iff_lieBracket_zero (X := X) (B := B) k conn).mpr curvature
  have D : IntegralBoxes (X := X) (B := B) (f := f) Y conn.val :=
    boxesOfCurvature (X := X) (B := B) (Y := Y) (f := f)
      bundle.val k conn inverseHol flat
  funext x
  apply Subtype.ext
  have hx₀ : f x.val = γ₀ 0 := x.property.trans γ₀.source.symm
  have hx₁ : f x.val = γ₁ 0 := x.property.trans γ₁.source.symm
  exact D.endpoints complete hom x.val x.property
    (l := odeLift complete sm₀ x.val hx₀) (m := odeLift complete sm₁ x.val hx₁)
    (D.odeHorizontal complete sm₀ x.val hx₀)
    (D.odeHorizontal complete sm₁ x.val hx₁)

end Curvature
end NzLean.HolomorphicConnections
end
