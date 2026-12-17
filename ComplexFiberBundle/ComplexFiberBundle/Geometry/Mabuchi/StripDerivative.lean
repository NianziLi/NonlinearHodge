import ComplexFiberBundle.Geometry.Mabuchi.RoofDerivativeBound

noncomputable section
open Filter Set Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}

private theorem segment_lipschitz {F : Type*} [MetricSpace F] {f : E → F} {L : ℝ≥0}
    (hD : Convex ℝ D) (h : ∀ x ∈ D, ∃ s ∈ 𝓝 x, LipschitzOnWith L f s) :
    LipschitzOnWith L f D := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  let p : ℝ → E := fun t => x + t • (y-x)
  have hp : Continuous p := by unfold p; fun_prop
  have hm : MapsTo p (Icc (0:ℝ) 1) D := by
    intro t ht
    have hh := hD hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [show p t = (1-t) • x + t • y by unfold p; rw [sub_smul,one_smul,smul_sub]; abel]
    exact hh
  let A := {t : ℝ | dist (f x) (f (p t)) ≤ L * (t * dist x y)}
  have hc : ContinuousOn (f ∘ p) (Icc (0:ℝ) 1) := by
    intro t ht
    obtain ⟨s,hs,hf⟩ := h _ (hm ht)
    exact ((hf.continuousOn.continuousAt hs).comp hp.continuousAt).continuousWithinAt
  have ha : IsClosed (A ∩ Icc 0 1) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le
      (show ContinuousOn (fun t => dist (f x) (f (p t))) (Icc (0:ℝ) 1) from
        fun t ht => Filter.Tendsto.dist tendsto_const_nhds (hc t ht))
      (show ContinuousOn (fun t : ℝ => (L:ℝ) * (t * dist x y)) (Icc (0:ℝ) 1) by fun_prop)
  have hi : Icc 0 1 ⊆ A := by
    apply ha.Icc_subset_of_forall_mem_nhdsWithin (by simp [A,p])
    rintro t ⟨hat,ht⟩
    obtain ⟨s,hs,hf⟩ := h (p t) (hm (Ico_subset_Icc_self ht))
    have hps : ∀ᶠ a in 𝓝[>] t, p a ∈ s :=
      (hp.continuousAt.tendsto.eventually hs).filter_mono nhdsWithin_le_nhds
    filter_upwards [hps,self_mem_nhdsWithin] with a has (hat' : t < a)
    have hd : dist (p t) (p a) = (a-t)*dist x y := by
      rw [dist_comm (p t),dist_eq_norm,dist_comm x,dist_eq_norm]
      simp only [p,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hat')]
    calc
      _ ≤ _ := dist_triangle (f x) (f (p t)) (f (p a))
      _ ≤ L * (t * dist x y) + L * dist (p t) (p a) :=
        add_le_add hat (hf.dist_le_mul _ (mem_of_mem_nhds hs) _ has)
      _ = L * (a * dist x y) := by rw [hd]; ring
  have he := hi (right_mem_Icc.mpr zero_le_one)
  simpa [A,p] using he

/-- The radius for the quadratic bound may shrink near the boundary.
The constant in the derivative estimate stays uniform along every segment. -/
theorem regular_of_quadratic {f : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (ho : IsOpen D) (hD : Convex ℝ D) (hc : ContinuousOn f D)
    (hq : ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ LocalRoof.QuadraticBound f x K r) :
    DifferentiableOn ℝ f D ∧ LipschitzOnWith (Real.toNNReal (3*K)) (fderiv ℝ f) D := by
  constructor
  · intro x hx
    obtain ⟨r,hr,hb⟩ := hq x hx
    exact (hb.taylor hr (hc.continuousAt (ho.mem_nhds hx))).1.differentiableWithinAt
  apply segment_lipschitz hD
  intro x hx
  obtain ⟨r,hr,hb⟩ := hq x hx
  let V := D ∩ ball x (r/16)
  refine ⟨V,inter_mem (ho.mem_nhds hx) (ball_mem_nhds _ (by positivity)),?_⟩
  have hh (y : E) (hy : y ∈ V) : ‖y-x‖ < r/16 := by rw [← dist_eq_norm]; exact hy.2
  refine (LocalRoof.QuadraticBound.derivative_lipschitz (V := V) (f := f) hK
    (by positivity : 0 < r/2) ?_ (fun y hy => hc.continuousAt (ho.mem_nhds hy.1)) ?_).2
  · intro u hu y hy v hv
    have ht := dist_triangle y u x
    simp only [dist_eq_norm] at ht
    exact hb y (by linarith only [ht,hy,hh u hu,hr]) v (by linarith only [hv,hr])
  · intro u hu v hv
    have ht := dist_triangle_right u v x
    simp only [dist_eq_norm] at ht
    linarith only [ht,hh u hu,hh v hv,hr]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
