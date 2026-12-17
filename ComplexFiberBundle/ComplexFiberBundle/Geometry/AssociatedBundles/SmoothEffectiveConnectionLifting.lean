import ComplexFiberBundle.Geometry.AssociatedBundles.PrincipalConnectionAtlas

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff
open NzLean.HolomorphicConnections.ReductionCharts
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
namespace NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting
universe u v

section Reduction

variable {S E V W G H X Y : Type u} {ι : Type v} [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace W H]
  [TopologicalSpace X] [TopologicalSpace Y] {U : Domains S ι}

/-- A holomorphic Lie quotient and its induced principal bundle projection.
The identity slice in a local product chart for the quotient submersion
is given by c. In submersion coordinates this is the slice w ↦ (w,0).
Here H represents G/N and N is q.ker. The construction applies in
particular to the ineffective kernel of the action in the corollary.
The two principal atlases use the original and induced trivializations. -/
structure Reduction (P : Principal U E V G X) (Q : Principal U E W H Y) where
  q : G →* H
  onto : Function.Surjective q
  hol : ∀ g : G, HolAt W (q ∘ (chartAt V g).symm) (chartAt V g g)
  quotientChart : ∃ c : W → G, c (origin W H) = 1 ∧ HolAt V c (origin W H) ∧
    ∀ᶠ w in 𝓝 (origin W H), q (c w) = (unitChart W H).symm w
  r : X → Y
  over : ∀ i s, s ∈ U.dom i → ∀ g : G,
    r (P.atlas.frame i s g) = Q.atlas.frame i s (q g)

variable {P : Principal U E V G X} {Q : Principal U E W H Y}

namespace Reduction

variable (R : Reduction P Q)

def pi : V →L[ℂ] W := dHom V W R.q

theorem linear_section : ∃ σ : W →L[ℂ] V, ∀ w, R.pi (σ w) = w := by
  obtain ⟨c,hc,hs,hp⟩ := R.quotientChart
  exact split_dHom (q := R.q) (R.hol 1) c hc hs hp

theorem gauge_eq (i j : ι) (s : S) (hi : s ∈ U.dom i) (hj : s ∈ U.dom j) :
    gauge Q.atlas i j s = R.q (gauge P.atlas i j s) := by
  have h := congrArg R.r (P.frame_eq i j s hi hj)
  rw [R.over i s hi, R.over j s hj, map_one] at h
  change Q.atlas.fiber i (Q.atlas.frame j s 1) = _
  rw [← h, Q.atlas.fiber_frame i s hi]

theorem project_turn (i j : ι) (s : S) (hi : s ∈ U.dom i)
    (hj : s ∈ U.dom j) (v : E) (a : V) :
    R.pi (P.turn i j s (v,a)) = Q.turn i j s (v,R.pi a) := by
  unfold pi Principal.turn
  refine jet_map P.lie Q.lie (q := R.q) (R.hol 1) (P.hol i j s hi hj)
    (Q.hol i j s hi hj) ?_ v a
  filter_upwards [backInOpen (V := E) s (U.opens i) hi,
    backInOpen (V := E) s (U.opens j) hj] with y hy hy'
  exact R.gauge_eq i j _ hy hy'

theorem project_adj (g : G) (a : V) :
    R.pi (adj V g a) = adj W (R.q g) (R.pi a) := by
  have hg := constHol (V := V) g (0 : V)
  have hk := constHol (V := W) (R.q g) (0 : V)
  have d := jet_map P.lie Q.lie (q := R.q) (R.hol 1) hg hk
    (Eventually.of_forall fun _ => rfl) (0 : V) a
  rw [jet_vertical P.lie hg, jet_vertical Q.lie hk] at d
  exact d

/-- Vertical component of the differential of the actual bundle projection
in the two product trivializations. The base component is the identity. -/
def dFiber (i : ι) (s : S) (g : G) : V →L[ℂ] W :=
  fderiv ℂ (fun u : V => unitChart W H ((R.q g)⁻¹ *
    Q.atlas.fiber i (R.r (P.atlas.frame i s (g * (unitChart V G).symm u)))))
    (origin V G)

theorem dFiber_eq (i : ι) (s : S) (hi : s ∈ U.dom i) (g : G) :
    R.dFiber i s g = R.pi := by
  unfold dFiber
  simp only [R.over i s hi, Q.atlas.fiber_frame i s hi, map_mul,
    inv_mul_cancel_left]
  rfl

end Reduction

variable [NormedSpace ℝ E] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

/-- Preservation of all complex affine combinations of two connections. -/
def IsAffine (F : Connection P → Connection Q) : Prop :=
  ∀ A B t, F (A.mix B t) = (F A).mix (F B) t

namespace Reduction

variable (R : Reduction P Q)

/-- The projected form annihilates the fundamental vectors of ker π. -/
theorem kills_vertical (A : Connection P) (i : ι) (s : S) (g : G)
    (ξ : V) (hξ : R.pi ξ = 0) : R.pi (A.read i s g 0 ξ) = 0 := by
  rw [A.normalized, hξ]

/-- Equivariance gives invariance of the projected form under ker Π. -/
theorem kernel_invariant (A : Connection P) (i : ι) (s : S) (g n : G)
    (hn : R.q n = 1) (v : E) (ξ : V) :
    R.pi (A.read i s (g * n) v (adj V n ξ)) = R.pi (A.read i s g v ξ) := by
  rw [A.equivariant, R.project_adj, hn, adj_one]

/-- Apply π to the local sections of the connection form. Naturality
of the gauge law proves descent on every overlap. -/
def descend (A : Connection P) : Connection Q where
  a := A.a.post R.pi
  compatible := by
    intro i j s hi hj v
    change R.pi (A.a.coeff j s v) = Q.turn i j s (v,R.pi (A.a.coeff i s v))
    rw [A.compatible i j s hi hj v, R.project_turn i j s hi hj]

theorem descend_value (A : Connection P) (i : ι) (s : S) (v : E) :
    (R.descend A).a.coeff i s v = R.pi (A.a.coeff i s v) := rfl

theorem descend_affine : IsAffine R.descend := by
  intro A B t
  apply Connection.ext_on
  intro i s hi v
  simp only [descend_value, Connection.mix_value, map_add, map_smul, map_sub]

/-- The equation π ∘ A = r*B on every total-space tangent vector. -/
def Pullback (A : Connection P) (B : Connection Q) : Prop :=
  ∀ i s, s ∈ U.dom i → ∀ (g : G) (v : E) (ξ : V),
    R.pi (A.read i s g v ξ) = B.read i s (R.q g) v (R.dFiber i s g ξ)

theorem pullback_iff (A : Connection P) (B : Connection Q) :
    R.Pullback A B ↔ R.descend A = B := by
  constructor
  · intro h
    apply Connection.ext_on
    intro i s hi v
    have d := h i s hi 1 v 0
    rw [R.dFiber_eq i s hi] at d
    rw [R.descend_value]
    simpa only [Connection.read, map_one, map_zero, adj_one, add_zero] using d
  · intro h
    subst B
    intro i s hi g v ξ
    rw [R.dFiber_eq i s hi g]
    unfold Connection.read
    rw [map_add, R.project_adj]
    rfl

/-- An adjoint-valued base form with values in 𝔫 = ker π. Its transition
law is the homogeneous adjoint law of the associated bundle P ×_G 𝔫. -/
structure KernelForm (R : Reduction P Q) where
  a : Forms U E V
  inKer : ∀ i s v, R.pi (a.coeff i s v) = 0
  tensorial : ∀ i j s, s ∈ U.dom i → s ∈ U.dom j → ∀ v : E,
    a.coeff j s v = adj V (gauge P.atlas i j s) (a.coeff i s v)

theorem KernelForm.ext_on {R : Reduction P Q} {α β : KernelForm R}
    (h : ∀ i s, s ∈ U.dom i → ∀ v, α.a.coeff i s v = β.a.coeff i s v) : α = β := by
  have e : α.a = β.a := Forms.ext_on h
  cases α with
  | mk a ha sa =>
    cases β with
    | mk b hb sb =>
      change a = b at e
      cases e
      rfl

/-- The tensorial form on P corresponding to a kernel-valued base form.
Only the base velocity occurs in this expression. -/
def tensorValue (ν : KernelForm R) (i : ι) (s : S) (g : G) (v : E) : V :=
  adj V g (ν.a.coeff i s v)

theorem tensor_kernel (ν : KernelForm R) (i : ι) (s : S) (g : G) (v : E) :
    R.pi (R.tensorValue ν i s g v) = 0 := by
  unfold tensorValue
  rw [R.project_adj, ν.inKer, map_zero]

theorem tensor_horizontal (ν : KernelForm R) (i : ι) (s : S) (g : G) :
    R.tensorValue ν i s g 0 = 0 := by
  simp only [tensorValue, map_zero]

theorem tensor_equivariant (ν : KernelForm R) (i : ι) (s : S) (g h : G) (v : E) :
    R.tensorValue ν i s (g * h) v = adj V h (R.tensorValue ν i s g v) := by
  unfold tensorValue
  rw [adj_mul P.lie]

theorem tensor_frame (ν : KernelForm R) (i j : ι) (s : S)
    (hi : s ∈ U.dom i) (hj : s ∈ U.dom j) (g : G) (v : E) :
    R.tensorValue ν i s (gauge P.atlas i j s * g) v = R.tensorValue ν j s g v := by
  unfold tensorValue
  rw [adj_mul P.lie, ν.tensorial i j s hi hj v]

def translate (A : Connection P) (ν : KernelForm R) : Connection P where
  a := A.a.plus ν.a
  compatible := by
    intro i j s hi hj v
    change A.a.coeff j s v + ν.a.coeff j s v =
      P.turn i j s (v,A.a.coeff i s v + ν.a.coeff i s v)
    rw [A.compatible i j s hi hj v, ν.tensorial i j s hi hj v,
      ← P.turn_vertical i j s hi hj, ← map_add]
    apply congrArg (fun z : E × V => P.turn i j s z)
    exact Prod.ext (add_zero v) rfl

theorem translate_value (A : Connection P) (ν : KernelForm R)
    (i : ι) (s : S) (g : G) (v : E) (ξ : V) :
    (R.translate A ν).read i s g v ξ = A.read i s g v ξ + R.tensorValue ν i s g v := by
  change adj V g (A.a.coeff i s v + ν.a.coeff i s v) + ξ =
    adj V g (A.a.coeff i s v) + ξ + adj V g (ν.a.coeff i s v)
  rw [map_add]
  abel

theorem descend_translate (A : Connection P) (ν : KernelForm R) :
    R.descend (R.translate A ν) = R.descend A := by
  apply Connection.ext_on
  intro i s hi v
  change R.pi (A.a.coeff i s v + ν.a.coeff i s v) = R.pi (A.a.coeff i s v)
  rw [map_add, ν.inKer, add_zero]

/-- The inhomogeneous terms cancel in the difference of two lifts. -/
def difference (A C : Connection P) (h : R.descend A = R.descend C) :
    KernelForm R where
  a := A.a.minus C.a
  inKer := by
    intro i s v
    change R.pi (A.a.coeff i s v - C.a.coeff i s v) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun B : Connection Q => B.a.coeff i s v) h
  tensorial := by
    intro i j s hi hj v
    change A.a.coeff j s v - C.a.coeff j s v =
      adj V (gauge P.atlas i j s) (A.a.coeff i s v - C.a.coeff i s v)
    rw [A.compatible i j s hi hj v, C.compatible i j s hi hj v,
      ← P.turn_vertical i j s hi hj, ← map_sub]
    apply congrArg (fun z : E × V => P.turn i j s z)
    exact Prod.ext (sub_self v) rfl

theorem fiber (A C : Connection P) :
    R.descend A = R.descend C ↔ ∃! ν : KernelForm R, A = R.translate C ν := by
  constructor
  · intro h
    let ν := R.difference A C h
    have ha : A = R.translate C ν := by
      apply Connection.ext_on
      intro i s hi v
      change A.a.coeff i s v = C.a.coeff i s v +
        (A.a.coeff i s v - C.a.coeff i s v)
      abel
    refine ⟨ν,ha,?_⟩
    intro μ hμ
    have he := hμ.symm.trans ha
    apply KernelForm.ext_on
    intro i s hi v
    have k := congrArg (fun F : Connection P => F.a.coeff i s v) he
    exact add_left_cancel (show C.a.coeff i s v + μ.a.coeff i s v =
      C.a.coeff i s v + ν.a.coeff i s v from k)
  · rintro ⟨ν,hν,_⟩
    rw [hν, R.descend_translate]

end Reduction

end Reduction

section Weights

variable {S E V : Type u} {ι : Type v} [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {U : Domains S ι}
  (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,E) S Set.univ)

theorem active_inside (hρ : ρ.IsSubordinate U.dom) {s : S} {i : ι}
    (hi : i ∈ ρ.finsupport s) : s ∈ U.dom i :=
  hρ i (subset_closure ((ρ.mem_finsupport s).mp hi))

theorem sum_weights (s : S) : ∑ i ∈ ρ.finsupport s, (ρ i s : ℂ) = 1 := by
  exact_mod_cast ρ.sum_finsupport s (Set.mem_univ s)

theorem weight_smul (r : ℝ) (a : V) : (r : ℂ) • a = r • a := by
  change (algebraMap ℝ ℂ r) • a = r • a
  rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

/-- Local finiteness turns the varying finite sum into an ordinary finite
sum near each point. Closed support subordination handles chart boundaries. -/
theorem weighted_smooth (hρ : ρ.IsSubordinate U.dom) {p : E → S} {x : E}
    (hp : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p x) (a : ι → E → V)
    (ha : ∀ i, p x ∈ U.dom i → ContDiffAt ℝ ∞ (a i) x) :
    ContDiffAt ℝ ∞ (fun y => ∑ i ∈ ρ.finsupport (p y),
      (ρ i (p y) : ℂ) • a i y) x := by
  classical
  have single (i : ι) : ContDiffAt ℝ ∞ (fun y => (ρ i (p y) : ℂ) • a i y) x := by
    by_cases h : p x ∈ tsupport (ρ i)
    · have hw : ContDiffAt ℝ ∞ (fun y => ρ i (p y)) x :=
        contMDiffAt_iff_contDiffAt.mp ((ρ i).contMDiff.contMDiffAt.comp x hp)
      have hw' := hw.smul (ha i (hρ i h))
      apply hw'.congr_of_eventuallyEq
      exact Eventually.of_forall fun y => weight_smul (ρ i (p y)) (a i y)
    · have ho : IsOpen ((tsupport (ρ i))ᶜ) := isClosed_closure.isOpen_compl
      have hc : ContDiffAt ℝ ∞ (fun _ : E => (0 : V)) x := contDiffAt_const
      apply hc.congr_of_eventuallyEq
      filter_upwards [hp.continuousAt (ho.mem_nhds h)] with y hy
      have hz : ρ i (p y) = 0 := by
        by_contra hn
        exact hy (subset_closure (show p y ∈ Function.support (ρ i) from hn))
      rw [hz, Complex.ofReal_zero, zero_smul]
  have fin (t : Finset ι) : ContDiffAt ℝ ∞
      (fun y => ∑ i ∈ t, (ρ i (p y) : ℂ) • a i y) x := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact (single i).add ih
  obtain ⟨t,ht,hfin⟩ := ρ.toPartitionOfUnity.locallyFinite_tsupport (p x)
  apply (fin hfin.toFinset).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt ht] with y hy
  apply Finset.sum_subset
  · intro i hi
    have hm : p y ∈ tsupport (ρ i) := subset_closure ((ρ.mem_finsupport (p y)).mp hi)
    apply hfin.mem_toFinset.mpr
    refine ⟨p y,?_⟩
    constructor <;> first | exact hm | exact hy
  · intro i _ hi
    have hz : ρ i (p y) = 0 := by
      by_contra hn
      exact hi ((ρ.mem_finsupport (p y)).mpr hn)
    rw [hz, Complex.ofReal_zero, zero_smul]

end Weights

section Lifting

variable {S E V W G H X Y : Type u} {ι : Type v} [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [ChartedSpace E S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace W H]
  [TopologicalSpace X] [TopologicalSpace Y] {U : Domains S ι}
  (P : Principal U E V G X) {Q : Principal U E W H Y}
  (σ : W →L[ℂ] V) (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,E) S Set.univ)

/-- In frame i lift the local potential by σ. In frame j extend it by the
principal connection formula. Average these extensions with base weights. -/
def averaged (B : Connection Q) (j : ι) (s : S) : E →ₗ[ℂ] V := by
  classical
  exact if s ∈ U.dom j then
    ∑ i ∈ ρ.finsupport s, (ρ i s : ℂ) •
      (P.turn i j s).toLinearMap.comp
        ((LinearMap.id : E →ₗ[ℂ] E).prod (σ.toLinearMap.comp (B.a.coeff i s)))
    else 0

theorem averaged_value (B : Connection Q) (j : ι) (s : S)
    (hj : s ∈ U.dom j) (v : E) :
    averaged P σ ρ B j s v = ∑ i ∈ ρ.finsupport s,
      (ρ i s : ℂ) • P.turn i j s (v,σ (B.a.coeff i s v)) := by
  classical
  unfold averaged
  rw [if_pos hj, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  rfl

def liftedForms (hρ : ρ.IsSubordinate U.dom) (B : Connection Q) : Forms U E V where
  coeff := averaged P σ ρ B
  off := by
    classical
    intro j s hj
    unfold averaged
    rw [if_neg hj]
  smooth := by
    intro j p x hp hj v
    let f := fun (i : ι) (y : E) => P.turn i j (p y)
      (velocity p y v,σ (B.a.coeff i (p y) (velocity p y v)))
    have hf : ∀ i, p x ∈ U.dom i → ContDiffAt ℝ ∞ (f i) x := by
      intro i hi
      have hs : ContDiffAt ℝ ∞
          (fun y => σ (B.a.coeff i (p y) (velocity p y v))) x :=
        (σ.restrictScalars ℝ).contDiff.contDiffAt.comp x (B.a.smooth i p x hp hi v)
      exact P.turn_smooth i j hp hi hj v hs
    apply (weighted_smooth ρ hρ hp.realSmooth f hf).congr_of_eventuallyEq
    filter_upwards [hp.realSmooth.continuousAt ((U.opens j).mem_nhds hj)] with y hy
    exact averaged_value P σ ρ B j (p y) hy (velocity p y v)

/-- The sum of the weights is one. Thus the base velocity in the
inhomogeneous gauge law is reproduced when the sum is transported. -/
def liftWith (hρ : ρ.IsSubordinate U.dom) (B : Connection Q) : Connection P where
  a := liftedForms P σ ρ hρ B
  compatible := by
    intro j k s hj hk v
    change averaged P σ ρ B k s v = P.turn j k s (v,averaged P σ ρ B j s v)
    rw [averaged_value P σ ρ B k s hk v, averaged_value P σ ρ B j s hj v]
    rw [linear_average (P.turn j k s) v (ρ.finsupport s)
      (fun i => (ρ i s : ℂ)) (sum_weights ρ s)
      (fun i => P.turn i j s (v,σ (B.a.coeff i s v)))]
    apply Finset.sum_congr rfl
    intro i hi
    have h := active_inside ρ hρ hi
    rw [P.turn_comp i j k s h hj hk]

theorem lift_value (hρ : ρ.IsSubordinate U.dom) (B : Connection Q)
    (j : ι) (s : S) (hj : s ∈ U.dom j) (v : E) :
    (liftWith P σ ρ hρ B).a.coeff j s v = ∑ i ∈ ρ.finsupport s,
      (ρ i s : ℂ) • P.turn i j s (v,σ (B.a.coeff i s v)) :=
  averaged_value P σ ρ B j s hj v

theorem lift_affine (hρ : ρ.IsSubordinate U.dom) :
    IsAffine (liftWith (Q := Q) P σ ρ hρ) := by
  intro B C t
  apply Connection.ext_on
  intro j s hj v
  rw [Connection.mix_value (liftWith P σ ρ hρ B) (liftWith P σ ρ hρ C) t j s v,
    lift_value P σ ρ hρ (B.mix C t) j s hj v,
    lift_value P σ ρ hρ B j s hj v, lift_value P σ ρ hρ C j s hj v]
  refine weighted_mix (ρ.finsupport s) (fun i => (ρ i s : ℂ)) t
    (fun i => P.turn i j s (v,σ (B.a.coeff i s v)))
    (fun i => P.turn i j s (v,σ (C.a.coeff i s v)))
    (fun i => P.turn i j s (v,σ ((B.mix C t).a.coeff i s v))) ?_
  intro i
  rw [Connection.mix_value, map_add, map_smul, map_sub, linear_mix]

theorem lift_projects (hρ : ρ.IsSubordinate U.dom) (R : Reduction P Q)
    (hσ : ∀ w, R.pi (σ w) = w) (B : Connection Q) :
    R.descend (liftWith P σ ρ hρ B) = B := by
  apply Connection.ext_on
  intro j s hj v
  rw [R.descend_value, lift_value P σ ρ hρ B j s hj v, map_sum]
  simp only [map_smul]
  calc
    _ = ∑ i ∈ ρ.finsupport s, (ρ i s : ℂ) • B.a.coeff j s v := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := active_inside ρ hρ hi
      rw [R.project_turn i j s h hj, hσ, ← B.compatible i j s h hj v]
    _ = B.a.coeff j s v := by
      rw [← Finset.sum_smul, sum_weights ρ s, one_smul]

end Lifting

section Conclusion

variable {S E V W G H X Y : Type u} {ι : Type v} [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [ChartedSpace E S] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) 1 S] [T2Space S] [SigmaCompactSpace S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ChartedSpace W H]
  [TopologicalSpace X] [TopologicalSpace Y] {U : Domains S ι}
  {P : Principal U E V G X} {Q : Principal U E W H Y}

open NonlinearHodge NonlinearHodge.PaperGeometry in
theorem subordinate_weights (U : Domains S ι) :
    ∃ ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,E) S Set.univ, ρ.IsSubordinate U.dom := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  letI : IsManifold 𝓘(ℝ,E) ∞ S := Submersion.underlyingRealManifold
  exact SmoothPartitionOfUnity.exists_isSubordinate _ isClosed_univ _
    (fun i => U.opens i) (fun s _ => Set.mem_iUnion.mpr (U.covers s))

/-- Effective reduction of smooth principal complex connections.
The first assertion gives unique descent, the second its affineness.
One affine lift works for all effective connections. Every translation
by a smooth tensorial ker(dₑΠ)-valued (1,0)-form is again a lift, and
every lift arises from a unique such translation. KernelForm represents
A^{1,0}(S,𝔫_P) in the principal atlas. -/
theorem affineLifting (R : Reduction P Q) :
    (∀ A : Connection P, ∃! B : Connection Q, R.Pullback A B) ∧
    IsAffine R.descend ∧
    ∃ L : Connection Q → Connection P, IsAffine L ∧
      (∀ B : Connection Q, R.Pullback (L B) B) ∧
      (∀ (B : Connection Q) (ν : Reduction.KernelForm R),
        R.Pullback (R.translate (L B) ν) B) ∧
      (∀ (B : Connection Q) (A : Connection P),
        R.Pullback A B ↔ ∃! ν : Reduction.KernelForm R, A = R.translate (L B) ν) := by
  refine ⟨?_, R.descend_affine, ?_⟩
  · intro A
    refine ⟨R.descend A, (R.pullback_iff A (R.descend A)).mpr rfl, ?_⟩
    intro B hB
    exact ((R.pullback_iff A B).mp hB).symm
  · obtain ⟨σ,hσ⟩ := R.linear_section
    obtain ⟨ρ,hρ⟩ := subordinate_weights (E := E) U
    let L : Connection Q → Connection P := liftWith P σ ρ hρ
    have hL (B : Connection Q) : R.descend (L B) = B :=
      lift_projects P σ ρ hρ R hσ B
    refine ⟨L, lift_affine (Q := Q) P σ ρ hρ, ?_, ?_, ?_⟩
    · intro B
      exact (R.pullback_iff (L B) B).mpr (hL B)
    · intro B ν
      exact (R.pullback_iff (R.translate (L B) ν) B).mpr
        ((R.descend_translate (L B) ν).trans (hL B))
    · intro B A
      rw [R.pullback_iff, ← R.fiber A (L B), hL B]

end Conclusion

end NzLean.ComplexGeometry.SmoothEffectiveConnectionLifting

end
