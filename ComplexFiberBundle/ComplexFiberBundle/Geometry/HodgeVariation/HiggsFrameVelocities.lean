import ComplexFiberBundle.Geometry.HodgeVariation.HiggsRightVelocityHol

noncomputable section
open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000
variable {G Z η : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {H : Charts G Z η} {e : η}
  {Q : Parameter} {u : Loc Q → G} {z : ℂ} {p : Q.Pts} {γ : ℂ → Q.Pts} {t : ℂ}

theorem joint_coefficient_diff {a : Loc Q → Z}
    (ha : jointAt (D := Q) a (z,γ t))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t) :
    DifferentiableAt ℂ (fun s => a (z,γ s)) t := by
  obtain ⟨g,hg,he⟩ := ha
  have hp : ContinuousAt γ t :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hγ.continuousAt
  have hn : ContinuousAt (fun s => (z,γ s)) t := continuousAt_const.prodMk hp
  have hd : DifferentiableAt ℂ (fun s => (z,(γ s).val)) t :=
    (differentiableAt_const _).prodMk hγ
  apply (hg.self_of_nhds.comp t hd).congr_of_eventuallyEq
  exact hn.eventually he

omit [IsTopologicalGroup G] in
theorem rightSpeed_congr {f g : ℂ → G} (h : f =ᶠ[𝓝 t] g) :
    rightSpeed H e f t = rightSpeed H e g t := by
  have he : rightChart H e f t =ᶠ[𝓝 t] rightChart H e g t := by
    filter_upwards [h] with s hs
    simp only [rightChart,hs,h.self_of_nhds]
  exact he.deriv_eq

theorem transition_velocity (hc : ComplexSemisimple H e)
    (hu : jointGroupAt (D := Q) H u (z,γ t))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    {v w : ℂ → G} (hv : RightArc H e v t)
    (hw : ∀ᶠ s in 𝓝 t, w s = u (z,γ s) * v s) :
    rightSpeed H e w t =
      rightSpeed H e (fun s => u (z,γ s)) t +
        adjointAt H e (u (z,γ t)) (rightSpeed H e v t) :=
  (rightSpeed_congr (H := H) (e := e) (g := fun s => u (z,γ s) * v s) hw).trans
    ((group_arc hc hu hγ).product_speed hv hc)

variable [FiniteDimensional ℂ Z]

/-- With the right logarithmic derivative convention, the bracket in the
infinitesimal change of frame is [Φᵢ,rᵢₖ]. The scalar is the coframe factor. -/
theorem higgs_overlap_velocity (hc : ComplexSemisimple H e)
    (hu : jointGroupAt (D := Q) H u (z,γ t))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    {a b : ℂ → Z} (hb : DifferentiableAt ℂ b t) (c : ℂ)
    (ha : ∀ᶠ s in 𝓝 t, a s = c • adjointAt H e (u (z,γ s)) (b s)) :
    c • adjointAt H e (u (z,γ t)) (deriv b t) =
      deriv a t + tangentBracket H e (a t) (rightSpeed H e (fun s => u (z,γ s)) t) := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  have hd := (((group_arc hc hu hγ).adjoint_velocity hc hb).const_smul c).congr_of_eventuallyEq ha
  rw [hd.deriv,ha.self_of_nhds,smul_add]
  let r := rightSpeed H e (fun s => u (z,γ s)) t
  let p := adjointAt H e (u (z,γ t)) (b t)
  let q := adjointAt H e (u (z,γ t)) (deriv b t)
  change c • q = (c • ⁅r,p⁆ + c • q) + ⁅c • p,r⁆
  rw [smul_lie,← lie_skew r p,smul_neg]
  abel

/-- Obtain holomorphic spatial velocities and the two differentiated
transition laws along a parameter arc of a genuine joint chart. -/
theorem joint_frame_velocities (hc : ComplexSemisimple H e)
    (hu : jointGroupAt (D := Q) H u (z,γ t))
    (hγ : DifferentiableAt ℂ (fun s => (γ s).val) t)
    {a : Loc Q → Z} (ha : jointAt (D := Q) a (z,γ t)) :
    let r := fun y => rightSpeed H e (fun s => u (y,γ s)) t
    let ψ := fun y => deriv (fun s => a (y,γ s)) t
    RightArc H e (fun s => u (z,γ s)) t ∧
    DifferentiableAt ℂ r z ∧ DifferentiableAt ℂ ψ z ∧
    DifferentiableAt ℂ (fun s => a (z,γ s)) t ∧
    (∀ v w : ℂ → G, RightArc H e v t →
      (∀ᶠ s in 𝓝 t, w s = u (z,γ s) * v s) →
        rightSpeed H e w t = r z + adjointAt H e (u (z,γ t)) (rightSpeed H e v t)) ∧
    ∀ (b : ℂ → Z) (c : ℂ), DifferentiableAt ℂ b t →
      (∀ᶠ s in 𝓝 t, a (z,γ s) = c • adjointAt H e (u (z,γ s)) (b s)) →
        c • adjointAt H e (u (z,γ t)) (deriv b t) =
          ψ z + tangentBracket H e (a (z,γ t)) (r z) := by
  exact ⟨group_arc hc hu hγ,rightSpeed_hol hc hu hγ,jointAt_deriv_hol ha hγ,
    joint_coefficient_diff ha hγ,fun _ _ => transition_velocity hc hu hγ,
    fun _ c hb => higgs_overlap_velocity hc hu hγ hb c⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
