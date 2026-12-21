import NonlinearBKNMorphism.Geometry.HarmonicMetric.TransportHiggs

/-!
# Higgs identities in a neighborhood of the section

The two transformation rules on the open overlap suffice for the
pseudocurvature conditions along the zero section. In particular all
derivative equalities below come from equalities on actual open sets.
-/

noncomputable section
open Filter
open scoped ContDiff Topology
namespace NonlinearBKNMorphism.HarmonicMetric.Gauge

set_option maxHeartbeats 900000

universe u
variable {B E : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℝ E] {U : Set B} (F : Gauge U E) (σ : B → E)
  (ho : IsOpen U) (hσ : ∀ t ∈ U, ContDiffAt ℝ ∞ σ t)
  {x : B × E} (hx : x.1 ∈ U)


omit [FiniteDimensional ℝ E] in
theorem forward_backward (y : B × E) : F.forward σ (F.backward σ y) = y := by
  simp [forward,backward]

variable {T G Z : FieldForm B E} {V : Set (B × E)}

include ho hσ in
theorem higgsAt (hV : IsOpen V)
    (hT : ∀ p ∈ V, ∀ v, DifferentiableAt ℂ (T v) p)
    (hc : ∀ p ∈ V, ∀ v w,
      fderiv ℂ (T w) p (0,T v p) - fderiv ℂ (T v) p (0,T w p) = 0)
    (hG : ∀ p ∈ V, p.1 ∈ U → ∀ v, G v (F.forward σ p) = dbar (F.coord σ) v p)
    (hZ : ∀ p ∈ V, p.1 ∈ U → ∀ v, Z v (F.forward σ p) = F.map p.1 (T v p))
    {t : B} (ht : t ∈ U) (hp : F.backward σ (t,0) ∈ V) : HiggsAt G Z t := by
  let W := Prod.fst ⁻¹' U ∩ F.backward σ ⁻¹' V
  have hW {y : B × E} (hy : y ∈ W) : ∀ᶠ y' in 𝓝 y, y' ∈ W :=
    inter_mem ((ho.preimage continuous_fst).mem_nhds hy.1)
      ((F.backward_smooth σ hσ y hy.1).continuousAt.preimage_mem_nhds (hV.mem_nhds hy.2))
  let H := part01 (F.horizontal σ)
  let L := F.verticalField σ T
  have he {y : B × E} (hy : y ∈ W) (v : B) : G v y = H v y ∧ Z v y = L v y := by
    obtain ⟨hu,hv⟩ := hy
    let x := F.backward σ y
    have hu' : x.1 ∈ U := hu
    have ey : y = F.forward σ x := (F.forward_backward σ y).symm
    rw [ey,hG _ hv hu',hZ _ hv hu']
    constructor
    · simp only [H,part01,horizontal,Pi.smul_apply,Pi.add_apply,F.transport_apply,
        dbar,base,Pi.zero_apply]
      rfl
    · rw [show L v = F.transport σ 0 (T v) from rfl,F.transport_apply,
        F.verticalDerivative σ hσ hu']
  have eq {y : B × E} (hy : y ∈ W) :
      (∀ v w, (dbar (G w) v - dbar (G v) w + vbracket (G v) (G w)) y = 0) ∧
      (∀ v w, (dbar (Z w) v + vbracket (G v) (Z w)) y = 0) ∧
      (∀ v w, vbracket (Z v) (Z w) y = 0) := by
    have hg (v : B) : G v =ᶠ[𝓝 y] H v := (hW hy).mono fun _ h => (he h v).1
    have hz (v : B) : Z v =ᶠ[𝓝 y] L v := (hW hy).mono fun _ h => (he h v).2
    have h := F.higgs_equations σ ho hσ (x := F.backward σ y) hy.1
      T (hT _ hy.2) (hc _ hy.2)
    rw [F.forward_backward] at h
    simp only [dbar,base,vbracket,act,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      fun v => (hg v).fderiv_eq (𝕜 := ℝ),fun v => (hz v).fderiv_eq (𝕜 := ℝ),
      fun v => (hg v).eq_of_nhds,fun v => (hz v).eq_of_nhds]
    exact h
  have hn : ∀ᶠ z in 𝓝 (0:E), (t,z) ∈ W :=
    (show ContinuousAt (fun z : E => (t,z)) 0 from
      continuousAt_const.prodMk_nhds continuousAt_id).eventually (hW ⟨ht,hp⟩)
  exact ⟨fun v w => hn.mono fun _ h => (eq h).1 v w,
    fun v w => hn.mono fun _ h => (eq h).2.1 v w,
    fun v w => hn.mono fun _ h => (eq h).2.2 v w⟩

end NonlinearBKNMorphism.HarmonicMetric.Gauge
