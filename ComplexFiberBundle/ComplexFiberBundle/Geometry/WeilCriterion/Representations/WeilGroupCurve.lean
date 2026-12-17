import ComplexFiberBundle.Analysis.ODE.PrincipalComplexODE
import ComplexFiberBundle.Algebra.LieGroups.HolomorphicActionCharts

/-! # Holomorphic integral curves of right-invariant fields -/

noncomputable section

open Filter Set Topology Metric
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry

open AssociatedHiggs

local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)
local notation "IC" => 𝓘(ℂ, ℂ)

variable {X B G : ComplexManifold} [Group G.carrier] (P : PrincipalGeometry X B G)

include P

/-- The coordinate vector field is holomorphic near the identity.
Its derivative under the inverse chart is the actual right-invariant field. -/
private theorem local_right_field (v : G.model) :
    ∀ᶠ w in 𝓝 (0 : G.model), MDifferentiableAt J(G) J(G) (decode G 1) w ∧
      mfderiv J(G) J(G) (decode G 1) w (by exact fundamental (localMul G) w v : G.model) =
        rightTangent G (decode G 1 w) v ∧
      DifferentiableAt ℂ (fun z => fundamental (localMul G) z v) w := by
  obtain ⟨U,hU,oU,h0⟩ := _root_.mem_nhds_iff.mp (localMul_eventually_differentiable G P.mul_hol)
  have hs : ContinuousAt (fun z : G.model => ((0 : G.model),z)) 0 :=
    continuous_const.continuousAt.prodMk continuous_id.continuousAt
  filter_upwards [(centeredTarget_open G (1 : G.carrier)).mem_nhds (zero_mem_centeredTarget G 1),
    localAction_fundamental_chart G G P.mul_hol 1, hs (oU.mem_nhds h0)] with w hw hv hwU
  refine ⟨decode_hol G hw, ?_, ?_⟩
  · let g := decode G 1 w
    have hg : g ∈ (chartAt G.model (1 : G.carrier)).source :=
      (chartAt G.model 1).map_target hw
    have eq : (decode G 1) ∘ (encode G 1) =ᶠ[𝓝 g] id := by
      filter_upwards [(chartAt G.model (1 : G.carrier)).open_source.mem_nhds hg] with x hx
      exact decode_encode G hx
    have inv := eq.mfderiv_eq (I := J(G)) (I' := J(G))
    have d : MDifferentiableAt J(G) J(G) (decode G 1) (encode G 1 g) := by
      rw [show encode G 1 g = w from encode_decode G hw]
      exact decode_hol G hw
    rw [mfderiv_comp g d (encode_hol G hg),
      show encode G 1 g = w from encode_decode G hw, mfderiv_id] at inv
    have field : fundamental (localMul G) w v =
        mfderiv J(G) J(G) (encode G 1) g (rightTangent G g v) := hv v
    rw [field]
    exact DFunLike.congr_fun inv (rightTangent G g v)
  · have h : ContDiffAt ℂ 2 (localMul G) (0,w) := by
      letI := FiniteDimensional.complete ℂ G.model
      exact (((MultiComplexRegularity.differentiableOn_analyticOnNhd oU
        (fun p hp => (hU hp).differentiableWithinAt)).contDiffOn oU.uniqueDiffOn).contDiffAt
        (oU.mem_nhds hwU)).of_le le_top
    exact fundamental_fixed_differentiableAt _ _ _ h

/-- Local holomorphic one-parameter curve with given right logarithmic
velocity. The time disc is chosen before evaluating any orbit. -/
theorem exists_right_curve (v : G.model) :
    ∃ r : ℝ, 0 < r ∧ ∃ γ : ℂ → G.carrier, γ 0 = 1 ∧
      ∀ z ∈ ball (0 : ℂ) r, MDifferentiableAt IC J(G) γ z ∧
        mfderiv IC J(G) γ z (1 : ℂ) = rightTangent G (γ z) v := by
  let F := fun q : ℂ × G.model => fundamental (localMul G) q.2 v
  have hs : ContinuousAt (Prod.snd : ℂ × G.model → G.model) (0,0) :=
    continuous_snd.continuousAt
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hs (P.local_right_field v))
  have hol : DifferentiableOn ℂ F (ball ((0 : ℂ),(0 : G.model)) ε) := by
    intro q hq
    exact ((hball hq).2.2.comp q differentiableAt_snd).differentiableWithinAt
  have hF : ContDiffOn ℂ 1 F (ball ((0 : ℂ),(0 : G.model)) ε) :=
    (MultiComplexRegularity.differentiableOn_contDiffOn_complex isOpen_ball hol).of_le
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨r,hr,_,y,h0,hy⟩ := ComplexODE.exists_solution_near F 0 0 hε hF
  refine ⟨r,hr,decode G 1 ∘ y, by rw [Function.comp_apply,h0,decode_zero],?_⟩
  intro z hz
  have pt : ((0 : ℂ),y z) ∈ ball ((0 : ℂ),(0 : G.model)) ε := by
    rw [mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hε, (mem_closedBall.mp (hy z hz).1).trans_lt (by linarith)⟩
  obtain ⟨hd,field,_⟩ := hball pt
  have dy := (hy z hz).2
  refine ⟨hd.comp z dy.differentiableAt.mdifferentiableAt, ?_⟩
  rw [mfderiv_comp z hd dy.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
  change mfderiv J(G) J(G) (decode G 1) (y z) (fderiv ℂ y z (1 : ℂ)) = _
  have hvel : fderiv ℂ y z (1 : ℂ) = F (z,y z) := dy.deriv
  rw [hvel]
  exact field

end NonlinearHodge.PaperGeometry.FlatCharts.PrincipalGeometry
