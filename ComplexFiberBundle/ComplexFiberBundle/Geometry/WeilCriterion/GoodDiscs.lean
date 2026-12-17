import ComplexFiberBundle.Geometry.WeilCriterion.HodgeCoverProjection
import ComplexFiberBundle.Geometry.WeilCriterion.EndDensitySeparation
import ComplexFiberBundle.Geometry.WeilCriterion.WeilCorollary

noncomputable section
open Filter TopologicalSpace Topology Set
open scoped Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Weil
open NonlinearHodge.PaperGeometry.Weil.Remak

namespace ComplexFiberBundle.Geometry.WeilCriterion

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ, ℂ)

variable {S ι : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}

/-- Coordinate discs used for the local connection computations. In
particular, there is no hypothesis on the rank of the Čech complex. -/
structure GoodDiscs (O : ι → Opens S) (J : ι → ι → S → ℂ →L[ℂ] ℂ) where
  frames : CurveFrames O J
  covers : ∀ s, ∃ i, s ∈ O i
  discs : ∀ i, ∃ R, (frames.chart i).target = Metric.ball 0 R
  doubles : ∀ i j, ((O i : Set S) ∩ O j).Nonempty → SimplyConnectedSpace ↥((O i : Set S) ∩ O j)
  triples : ∀ i j k, IsPreconnected ((O i : Set S) ∩ O j ∩ O k)

namespace GoodDiscs
variable (F : GoodDiscs O J)

include F in
theorem pair (i j : ι) : IsPreconnected ((O i : Set S) ∩ O j) := by
  simpa only [Set.inter_assoc, Set.inter_self] using F.triples i j j

include F in
theorem single (i : ι) : IsPreconnected (O i : Set S) := by
  simpa only [Set.inter_self] using F.pair i i

def lifts {G L : Type} [TopologicalSpace G] [Group G] [Group L] [TopologicalSpace L]
    (p : L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    {g : ι → ι → S → G} (cont : ∀ i j, ContinuousOn (g i j) ((O i : Set S) ∩ O j))
    (cocycle : ∀ i j k s, s ∈ O i → s ∈ O j → s ∈ O k → g j k s * g i j s = g i k s) :
    LiftedTransitions p O g :=
  (LiftedTransitions.nonempty_of_simplyConnected cover onto F.doubles cont cocycle).some

/-- A compatible family of holomorphic scalar functions has one common
constant value on the whole cover. -/
theorem hol_constant (F : GoodDiscs O J) [CompactSpace S] [ConnectedSpace S]
    (f : ι → S → ℂ) (hol : ∀ i, MDifferentiableOn IC IC (f i) (O i))
    (agree : ∀ i j s, s ∈ O i → s ∈ O j → f i s = f j s) :
    ∃ c : ℂ, ∀ i s, s ∈ O i → f i s = c := by
  choose u hu using F.covers
  let g := fun s => f (u s) s
  have eq (i : ι) (s : S) (hs : s ∈ O i) : g s = f i s := agree _ _ s (hu s) hs
  have cont : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn := (O (u x)).isOpen.mem_nhds (hu x)
    apply ((hol (u x)).mdifferentiableAt hn).continuousAt.congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    exact eq _ _ hy
  obtain ⟨x,_,hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (Complex.continuous_im.comp cont).continuousOn
  have top : IsClopen {s | g s = g x} := by
    refine ⟨isClosed_eq cont continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
    intro y hy
    change g y = g x at hy
    obtain ⟨c,hc⟩ := constant_of_im_max F.frames (F.single (u y)) (hol (u y)) (hu y) (by
      intro z hz
      rw [← eq (u y) z hz, ← eq (u y) y (hu y), hy]
      exact hmax (mem_univ z))
    filter_upwards [(O (u y)).isOpen.mem_nhds (hu y)] with z hz
    rw [← hy, eq (u y) z hz, eq (u y) y (hu y), hc z hz, hc y (hu y)]
  refine ⟨g x, fun i s hs => ?_⟩
  rw [← eq i s hs]
  exact show s ∈ {y | g y = g x} from (top.eq_univ ⟨x,rfl⟩).symm ▸ mem_univ s

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
/-- For each scalar, the determinant of the shifted endomorphism is a
global holomorphic function, hence constant on a compact connected curve. -/
theorem evalConstant (F : GoodDiscs O J) {A : Bundle O V}
    [CompactSpace S] [ConnectedSpace S] (L : Hom A A) (z : ℂ) :
    ∃ c : ℂ, ∀ i s, s ∈ O i → (L.matrix i s).toLinearMap.charpoly.eval z = c := by
  simp_rw [eval_end_charpoly]
  let B (i : ι) (s : S) := z • ContinuousLinearMap.id ℂ V - L.matrix i s
  apply F.hol_constant (fun i s => LinearMap.det (B i s).toLinearMap)
  · intro i s hs
    have hd : MDifferentiableAt IC 𝓘(ℂ,V →L[ℂ] V) (B i) s :=
      mdifferentiableAt_const.sub ((L.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hs))
    exact ((differentiable_end_det (B i s)).comp_mdifferentiableAt hd).mdifferentiableWithinAt
  · intro i j s hi hj
    have h : (A.T i j s).toLinearMap.comp (B i s).toLinearMap =
        (B j s).toLinearMap.comp (A.T i j s).toLinearMap := by
      apply LinearMap.ext
      intro w
      change A.T i j s (z • w - L.matrix i s w) =
        z • A.T i j s w - L.matrix j s (A.T i j s w)
      rw [map_sub, map_smul, L.comm i j s hi hj]
    apply mul_left_cancel₀ (A.det_ne_zero i j s hi hj)
    rw [← LinearMap.det_comp, h, LinearMap.det_comp, mul_comm]

/-- All fibers of a holomorphic bundle endomorphism have one common
monic characteristic polynomial, independent of both point and frame. -/
theorem commonPolynomial (F : GoodDiscs O J) (A : Bundle O V)
    [CompactSpace S] [ConnectedSpace S] (a : EndAlgebra A) :
    ∃ p : Polynomial ℂ, p.Monic ∧
      ∀ i (s : (O i : Set S)), (a.val i s).toLinearMap.charpoly = p := by
  obtain ⟨L, hL⟩ := a.property
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨j, hj⟩ := F.covers x
  refine ⟨(L.matrix j x).toLinearMap.charpoly, LinearMap.charpoly_monic _, ?_⟩
  intro i s
  rw [← hL i s]
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_univ : (Set.univ : Set ℂ).Infinite).mono
  intro z _
  obtain ⟨c, hc⟩ := F.evalConstant L z
  exact (hc i s s.property).trans (hc j x hj).symm

local instance characterAction {Γ : Type} [Group Γ] : Module (MonoidAlgebra ℂ Γ) ℂ :=
  characterCoefficientModule
local instance scalarTowerForGoodDiscs {Γ : Type} [Group Γ] : IsScalarTower ℂ (MonoidAlgebra ℂ Γ) ℂ := characterCoefficientTower

def detLogs (A : Bundle O V) : LineTransitionLogs (E := ℂ) O :=
  (A.exists_detLogs F.doubles).choose

/-- Degree zero of the determinant, tested on its complex first Chern
cocycle. The following comparison recovers exactly the old integral
degree-zero condition wherever a fundamental cycle was chosen. -/
def DetChernZero (A : Bundle O V) : Prop := (F.detLogs A).ChernExact

theorem agrees_with_degree [Fintype ι] (D : CurveCover O J) (A : Bundle O V) :
    DetChernZero ⟨D.frames,D.covers,D.discs,D.doubles,D.triples⟩ A ↔ A.degree D = 0 :=
  ((A.detLogs D).degree_eq_zero_iff D.trace D.triples).symm

omit [FiniteDimensional ℂ V] in
theorem scalar_forms {A : Bundle O V} (L : LineTransitionLogs (E := ℂ) O) :
    ScalarExact O J (traceShift F.frames A) ↔
      Nonempty (ConnectionForms O L.transition J (traceShift F.frames A)) := by
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨⟨b,hb,?_⟩⟩
    intro i j s hi hj v
    rw [characterCoefficient_of,h i j s hi hj v]
    abel
  · rintro ⟨a⟩
    refine ⟨a.coeff,a.hol,?_⟩
    intro i j s hi hj v
    rw [a.overlap i j s hi hj v,characterCoefficient_of]
    abel

variable [CompactSpace S] [ConnectedSpace S] [T2Space S] [Fintype ι]

omit [ConnectedSpace S] [Fintype ι] in
theorem trace_criterion (A : Bundle O V) :
    ScalarExact O J (traceShift F.frames A) ↔ F.DetChernZero A := by
  have law : (F.detLogs A).IsLogShift F.frames (traceShift F.frames A) :=
    fun i j s hi hj v =>
      (A.dLogDet F.frames _ (A.exists_detLogs F.doubles).choose_spec i j s hi hj v).symm
  exact (F.scalar_forms (F.detLogs A)).trans ((F.detLogs A).forms_iff_chernExact F.frames F.discs
    F.pair (hodgeDiscProjection F.frames F.covers F.discs F.pair) law)

theorem atiyah_weil_discs (A : Bundle O V) (ind : Indecomposable A) :
    Nonempty (Forms F.frames A) ↔ F.DetChernZero A := by
  constructor
  · rintro ⟨u⟩
    exact (F.trace_criterion A).mp (trace_exact_of_forms F.frames A u)
  · intro h
    have trace := (F.trace_criterion A).mpr h
    apply (forms_iff_atiyah_exact F.frames A).mpr
    apply ComplexFiberBundle.Cohomology.SerreDuality.serreSeparation F.frames F.covers A
    intro L
    obtain ⟨c,N,nil,eq⟩ := scalar_remainder_of_integral A ind (fun a =>
      integral_of_const_charpoly A a (F.commonPolynomial A a)) L
    exact test_exact_of_scalar_remainder F.frames A trace L N c eq
      (nilpotent_trace_exact F.frames N nil)

end GoodDiscs
end ComplexFiberBundle.Geometry.WeilCriterion
end
