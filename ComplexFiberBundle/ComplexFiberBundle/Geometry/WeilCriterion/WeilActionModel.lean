import ComplexFiberBundle.Geometry.WeilCriterion.WeilCompactRetraction
import ComplexFiberBundle.Geometry.AssociatedBundles.FiniteSplittingOfReductiveAction
import ComplexFiberBundle.Geometry.AssociatedBundles.AssociatedLiftChartChange
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilEffectiveAction
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilAssociatedDescent
import ComplexFiberBundle.Geometry.WeilCriterion.WeilAtlasInverse
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilCechCharacteristic

noncomputable section
open TopologicalSpace Topology Filter
open scoped Manifold ContDiff Classical
open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Algebra.LieAlgebras (IsReductiveComplexGroup)
open CoverDolbeault AdaptedFrames FlatCharts
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau
open NzLean.HolomorphicConnections.AssociatedLiftChartChange
namespace NonlinearHodge.PaperGeometry.Weil.Associated
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ,ℂ)
local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)
local notation "I(" V ")" => 𝓘(ℂ, V)

theorem complexSmooth {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {u : V → W} {x : V}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ u y) : ContDiffAt ℂ ∞ u x := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  let : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  obtain ⟨U,hU,oU,hx⟩ := mem_nhds_iff.mp h
  exact (MultiComplexRegularity.differentiableOn_contDiffOn_complex oU
    (show DifferentiableOn ℂ u U from fun y hy =>
      (show DifferentiableAt ℂ u y from hU hy).differentiableWithinAt)).contDiffAt
      (oU.mem_nhds hx)

variable {M N D : ComplexManifold}

theorem frameHol {c y : M.carrier} (hy : y ∈ (frame M c).source) :
    MDifferentiableAt J(M) J(M) (frame M c) y := by
  have h : ContMDiffOn J(M) J(M) ω (frame M c) (frame M c).source :=
    contMDiffOn_chart
  exact (h.contMDiffAt ((frame M c).open_source.mem_nhds hy)).mdifferentiableAt (by simp)

theorem backHol {c : M.carrier} {z : M.model} (hz : z ∈ (frame M c).target) :
    MDifferentiableAt J(M) J(M) (back M c) z := by
  have h : ContMDiffOn J(M) J(M) ω (frame M c).symm (frame M c).target :=
    contMDiffOn_chart_symm
  exact (h.contMDiffAt ((frame M c).open_target.mem_nhds hz)).mdifferentiableAt (by simp)

theorem asRegular {f : M.carrier → N.carrier} (hf : MDifferentiable J(M) J(N) f)
    {x : M.carrier} {c : N.carrier} (hc : f x ∈ (frame N c).source) :
    Regular M N x c f := by
  have hm := (frame M x).map_source (here M x)
  have hn : ∀ᶠ z in 𝓝 (center M x), f (back M x z) ∈ (frame N c).source := by
    apply ((hf _).continuousAt.comp (backHol hm).continuousAt).eventually
    exact (frame N c).open_source.mem_nhds (by change f (back M x (center M x)) ∈ _; rwa [back_center])
  refine ⟨hn,complexSmooth ?_⟩
  filter_upwards [hn, (frame M x).open_target.mem_nhds hm] with z hz hzm
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((frameHol hz).comp z ((hf _).comp z (backHol hzm)))

theorem asHolTwo {f : M.carrier → N.carrier → D.carrier}
    (hf : MDifferentiable (J(M).prod J(N)) J(D) (fun z : M.carrier × N.carrier =>
      f z.1 z.2)) : HolTwo M N D f := by
  intro x y c hc
  let u := fun z : M.model × N.model => (back M x z.1,back N y z.2)
  let v := fun z : M.carrier × N.carrier => f z.1 z.2
  have hu (z : M.model × N.model) (h : z.1 ∈ (frame M x).target)
      (l : z.2 ∈ (frame N y).target) :
      MDifferentiableAt I(M.model × N.model) (J(M).prod J(N)) u z :=
    ((backHol h).comp z (mdifferentiableAt_iff_differentiableAt.mpr
      differentiableAt_fst)).prodMk ((backHol l).comp z
      (mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd))
  have hm := (frame M x).map_source (here M x)
  have hn := (frame N y).map_source (here N y)
  let a := (center M x, center N y)
  have hd : ∀ᶠ z in 𝓝 a, v (u z) ∈ (frame D c).source := by
    apply ((hf _).continuousAt.comp (hu a hm hn).continuousAt).eventually
    exact (frame D c).open_source.mem_nhds (by simpa only [Function.comp_apply,v,u,a,back_center])
  refine ⟨hd, complexSmooth ?_⟩
  filter_upwards [hd, ((frame M x).open_target.prod (frame N y).open_target).mem_nhds
    (show a ∈ (frame M x).target ×ˢ (frame N y).target from ⟨hm,hn⟩)] with z hz hzl
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((frameHol hz).comp z ((hf _).comp z (hu z hzl.1 hzl.2)))

theorem jac_eq_td {f : M.carrier → N.carrier} {x : M.carrier} {y : N.carrier}
    (hf : MDifferentiableAt J(M) J(N) f x) (he : f x = y) :
    jac M N x y f = td J(M) J(N) f x := by
  subst y
  unfold td mfderiv
  rw [ite_eq_left hf]
  simp only [mfld_simps,fderivWithin_univ]
  rfl

theorem frameD {c y : M.carrier} (hy : y ∈ (frame M c).source) :
    td J(M) J(M) (frame M c) y = jac M M y c id := by
  unfold td mfderiv
  rw [ite_eq_left (frameHol hy)]
  simp only [mfld_simps,fderivWithin_univ]
  rfl

theorem centerD (M : ComplexManifold) (y : M.carrier) (v : M.model) :
    td J(M) J(M) (frame M y) y v = v := by
  rw [frameD (here M y),jac_eq_td (M := M) (N := M) mdifferentiableAt_id (show id y = y from rfl),td_id]

variable {G Y B Total : ComplexManifold.{0}} [Group G.carrier] [MulAction G.carrier Y.carrier]
    (bundle : PrincipalGeometry Total B G)

def Joint (G Y : ComplexManifold) [Group G.carrier] [MulAction G.carrier Y.carrier] : Prop :=
  MDifferentiable (J(G).prod J(Y)) J(Y) (fun z : G.carrier × Y.carrier => z.1 • z.2)

theorem Joint.charts (A : Joint G Y) : HolAction G Y := asHolTwo A

theorem Joint.orbit (A : Joint G Y) (y : Y.carrier) :
    MDifferentiable J(G) J(Y) (fun g : G.carrier => g • y) :=
  fun g => (A (g,y)).comp g (mdifferentiableAt_id.prodMk mdifferentiableAt_const)

theorem Joint.move (A : Joint G Y) (g : G.carrier) :
    MDifferentiable J(Y) J(Y) (fun y : Y.carrier => g • y) :=
  fun y => (A (g,y)).comp y (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

include bundle in
theorem groupCharts : ComplexGroup G :=
  ⟨asHolTwo bundle.mul_hol, fun _ _ h => asRegular bundle.inv_hol h⟩

include bundle in
theorem adBridge (g : G.carrier) (v : G.model) :
    adjoint G g v = PrincipalGeometry.adjointTangent G g v := by
  have h : MDifferentiableAt J(G) J(G) (conjugation G g) 1 :=
    (bundle.rightMultiplication_holomorphic g⁻¹ (g*1)).comp (1 : G.carrier)
      ((bundle.mul_hol (g,1)).comp (1 : G.carrier)
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
  change jac G G 1 1 (conjugation G g) v = _
  rw [jac_eq_td h (by simp [conjugation])]
  rfl

/-- Graph slopes use the positive orbit differential. The paper's
connection one-form uses the opposite sign. -/
def velocity (A : Joint G Y) : G.model →ₗ[ℂ] H0 Y := -tau0 A.charts

theorem velocity_apply (A : Joint G Y) (v : G.model) (y : Y.carrier) :
    (velocity A v).val y = td J(G) J(Y) (fun g : G.carrier => g • y) 1 v := by
  change -(- (jac G Y 1 y (fun g : G.carrier => g • y) v)) = _
  rw [neg_neg,jac_eq_td (A.orbit y 1) (one_smul G.carrier y)]

theorem move_eval (A : Joint G Y) (g : G.carrier) (v : H0 Y) (y : Y.carrier) :
    (moveFields A.charts g v).val (g • y) =
      td J(Y) J(Y) (fun z : Y.carrier => g • z) y (v.val y) := by
  change leftDerivative G Y g (g⁻¹ • (g • y)) (v.val (g⁻¹ • (g • y))) = _
  rw [inv_smul_smul, leftDerivative, jac_eq_td (A.move g y) rfl]

include bundle in
theorem velocity_ad (A : Joint G Y) (g : G.carrier) (v : G.model) :
    velocity A (PrincipalGeometry.adjointTangent G g v) = moveFields A.charts g (velocity A v) := by
  rw [← adBridge bundle g v]
  apply Subtype.ext
  funext z
  obtain ⟨y, rfl⟩ : ∃ y : Y.carrier, g • y = z := ⟨g⁻¹ • z,smul_inv_smul _ _⟩
  rw [move_eval A, ← jac_eq_td (A.move g y) rfl]
  change -((tau0 A.charts (adjoint G g v)).val (g • y)) =
    leftDerivative G Y g y (-((tau0 A.charts v).val y))
  rw [equivariant (groupCharts bundle),map_neg]

include bundle in
theorem projection [LieGroup J(G) ⊤ G.carrier] [ConnectedSpace G.carrier]
    [FiniteDimensional ℂ (H0 Y)] [FaithfulSMul G.carrier Y.carrier]
    (A : Joint G Y) (red : IsReductiveComplexGroup G) :
    ∃ p : H0 Y →ₗ[ℂ] G.model, Function.LeftInverse p (velocity A) ∧
      ∀ g v, p (moveFields A.charts g v) = PrincipalGeometry.adjointTangent G g (p v) := by
  have inj : Function.Injective (quotientMap A.charts) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have vz := (quotient_zero_iff A.charts v).mp hv
    apply zero_of_zero_orbit_derivatives bundle A.orbit
    intro y
    have hz : velocity A v = 0 := by rw [velocity,LinearMap.neg_apply,vz,neg_zero]
    exact (velocity_apply A v y).symm.trans (congrArg (fun w : H0 Y => w.val y) hz)
  let e := LinearEquiv.ofBijective (quotientMap A.charts)
    ⟨inj, Submodule.mkQ_surjective _⟩
  have hg := groupCharts bundle
  let : FiniteDimensional ℂ (Effective A.charts) :=
    FiniteDimensional.of_injective (tauHat0 A.charts) (tauHat0_injective A.charts)
  obtain ⟨r,hr,hrG⟩ := retract_of_reductive red (effectiveRep hg A.charts)
    (fieldRep hg A.charts) (tauHat0 A.charts) (tauIntertwines hg A.charts)
    (tauHat0_injective A.charts)
  refine ⟨-(e.symm.toLinearMap.comp r), ?_, ?_⟩
  · intro v
    change -(e.symm (r (-(tau0 A.charts v)))) = v
    rw [map_neg,map_neg,neg_neg,← tauHat0_quotient,hr]
    exact e.symm_apply_apply v
  · intro g v
    change -(e.symm (r (moveFields A.charts g v))) =
      PrincipalGeometry.adjointTangent G g (-(e.symm (r v)))
    have h : r (moveFields A.charts g v) = effectiveAction A.charts g (r v) := hrG g v
    rw [h,map_neg,← adBridge bundle]
    apply congrArg Neg.neg
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (effectiveAction A.charts g) (e.apply_symm_apply (r v)).symm).trans
      (effectiveAction_quotient (groupCharts bundle) A.charts g _)
end NonlinearHodge.PaperGeometry.Weil.Associated
