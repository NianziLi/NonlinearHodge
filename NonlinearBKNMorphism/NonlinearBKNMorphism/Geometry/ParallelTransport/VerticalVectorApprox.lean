import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalBeltramiColumns

/-! # Quantitative homotopy for vertical endomorphism fields

Apply the scalar homotopy to individual columns of a matrix expressed
in the standard complex coordinates. The result controls the full real
derivatives of a vector-valued correction, together with a separate
bound on its error in terms of the antisymmetric derivative.
-/

noncomputable section
open Complex Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff
open NzLean.HolomorphicConnections.FiberHomotopy

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

variable {n m : ℕ} {r b M : ℝ} {C : ℕ → ℝ}
    {A : Field n m} {U : Set (TotalModel n m)}

def rate (C : ℕ → ℝ) (r b : ℝ) (m k : ℕ) :=
  jetFactor r b (C (k+1) * (b-r)⁻¹ ^ (k+1)) 1 k ^ m

theorem rate_nonneg (hC : ∀ k, 1 ≤ C k) (hr : 0 ≤ r) (hb : r < b) (m k : ℕ) :
    0 ≤ rate C r b m k := by
  have hc := zero_le_one.trans (hC (k+1))
  have ht := hr.trans hb.le
  have hd := sub_pos.mpr hb
  unfold rate jetFactor
  positivity

def JetAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (M : ℝ) (f : E → F) (x : E) : Prop :=
  ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j f x‖ ≤ M

/-- A vector-valued potential u with a correction v supplied by the curl.
The two estimates hold independently, simultaneously for every order. -/
structure VectorApprox (C : ℕ → ℝ) (r b : ℝ) (A : Field n m)
    (u : TotalModel n m → Coord m) (v : Fin m → TotalModel n m → Coord m) : Prop where
  smooth : ContDiff ℝ ∞ u
  smoothError : ∀ i, ContDiff ℝ ∞ (v i)
  identity : ∀ x, ‖x‖ ≤ r → ∀ i,
    (A x - antiPart (standard m) (verticalD u x)) (axis i) = v i x
  potential : ∀ k M, 0 ≤ M → (∀ x, ‖x‖ ≤ b → JetAt k M A x) →
    ∀ x, ‖x‖ ≤ r → JetAt k (rate C r b m k * M) u x
  error : ∀ k M, 0 ≤ M →
    (∀ l i j, ∀ x, ‖x‖ ≤ b → Jet k M (curl (box n m) (entry A l) i j) x) →
    ∀ i x, ‖x‖ ≤ b → JetAt k (rate C r b m k * M) (v i) x

/-- The data may depend real-smoothly on all base parameters. -/
theorem verticalVectorApprox :
    ∃ C : ℕ → ℝ, (∀ k, 1 ≤ C k) ∧ ∀ (r b : ℝ), 1/2 ≤ r → r < b → b ≤ 1 →
      ∀ (n m : ℕ) (U : Set (TotalModel n m)), IsOpen U → closedBall 0 b ⊆ U →
      ∀ A : Field n m, ContDiffOn ℝ ∞ A U → ∃ u v, VectorApprox C r b A u v := by
  obtain ⟨C,hC,h⟩ := fiberDolbeaultLocalJets
  refine ⟨C,hC,?_⟩
  intro r b hr hb hb₁ n m U ho hsub A ha
  have hr₀ : 0 ≤ r := by linarith
  have hb₀ := hr₀.trans hb.le
  obtain ⟨P,Q,hp⟩ := h r b hr hb hb₁ (Fin m) _ (box n m)
    (List.finRange m) (List.nodup_finRange m) _ U (box_stable hb₀)
      (isCompact_closedBall _ _) ho hsub
  let u : TotalModel n m → Coord m := fun x l => P (entry A l) x
  let v : Fin m → TotalModel n m → Coord m :=
    fun i x l => Q (curl (box n m) (entry A l)) i x
  have su : ContDiff ℝ ∞ u :=
    contDiff_pi.mpr fun l => hp.smoothP _ (smooth_entry ha l)
  have sv (i : Fin m) : ContDiff ℝ ∞ (v i) :=
    contDiff_pi.mpr fun l => hp.smoothQ _ (curl_smooth ho ha l) i
  have mem {x : TotalModel n m} (hx : ‖x‖ ≤ b) : x ∈ closedBall 0 b := by
    rwa [mem_closedBall,dist_zero_right]
  refine ⟨u,v,su,sv,?_,?_,?_⟩
  · intro x hx i
    funext l
    have eq := hp.identity _ (smooth_entry ha l) x (mem (hx.trans hb.le))
      (box_inner hx) i (List.mem_finRange i)
    have he : antiPart (standard m) (verticalD u x) (axis i) l + v i x l =
        A x (axis i) l := by
      rw [← bar_component (su.differentiable (by simp) x)]
      exact eq
    rw [sub_apply,Pi.sub_apply, ← he,add_sub_cancel_left]
  · intro k M hM hA x hx j hj
    have hN := mul_nonneg (rate_nonneg hC hr₀ hb m k) hM
    refine component_bound su.contDiffAt hN ?_
    intro l
    have hi (i : Fin m) (y : TotalModel n m) (hy : y ∈ closedBall 0 b) :
        Jet k M (entry A l i) y := by
      intro d hd
      have h' : ‖y‖ ≤ b := by rwa [mem_closedBall,dist_zero_right] at hy
      exact (norm_entry (ha.contDiffAt (ho.mem_nhds (hsub hy))) l i d).trans (hA y h' d hd)
    have e := (hp.estimates k 1 le_rfl (proj_bound n m) M hM).1 _
      (smooth_entry ha l) hi x (mem (hx.trans hb.le)) (box_inner hx) j hj
    rw [List.length_finRange] at e
    exact e
  · intro k M hM hG i x hx j hj
    have hN := mul_nonneg (rate_nonneg hC hr₀ hb m k) hM
    refine component_bound (sv i).contDiffAt hN ?_
    intro l
    have hi (i j : Fin m) (y : TotalModel n m) (hy : y ∈ closedBall 0 b) :
        Jet k M (curl (box n m) (entry A l) i j) y :=
      hG l i j y (by rwa [mem_closedBall,dist_zero_right] at hy)
    have e := (hp.estimates k 1 le_rfl (proj_bound n m) M hM).2 _
      (curl_smooth ho ha l) hi i x (mem hx) j hj
    rw [List.length_finRange] at e
    exact e

variable {u : TotalModel n m → Coord m} {v : Fin m → TotalModel n m → Coord m}

theorem VectorApprox.quadratic (hv : VectorApprox C r b A u v)
    (hC : ∀ k, 1 ≤ C k) (hr : 0 ≤ r) (hb : r < b)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hA : ∀ x, ‖x‖ ≤ b → DifferentiableAt ℝ A x ∧
      (∀ w, A x (standard m w) = -standard m (A x w)) ∧
      ‖A x‖ ≤ a ∧ ‖fderiv ℝ A x‖ ≤ d ∧ Compatible (standard m) A x)
    {x : TotalModel n m} (hx : ‖x‖ ≤ r) :
    ‖A x + antiPart (standard m) (-verticalD u x)‖ ≤
      m * (rate C r b m 0 * (2 * d * a)) := by
  have H : ∀ l i j, ∀ y, ‖y‖ ≤ b →
      Jet 0 (2*d*a) (curl (box n m) (entry A l) i j) y := by
    intro l i j y hy t ht
    obtain ⟨hs,_,h₀,h₁,hc⟩ := hA y hy
    rw [Nat.eq_zero_of_le_zero ht, norm_iteratedFDeriv_zero]
    exact (curl_entry_bound hs hc l i j).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ zero_le_two) h₀
        (norm_nonneg _) (mul_nonneg zero_le_two hd))
  have hq := hv.error 0 (2*d*a) (by positivity) H
  have hn := mul_nonneg (rate_nonneg hC hr hb m 0) (show 0 ≤ 2*d*a by positivity)
  rw [anti_minus,← sub_eq_add_neg]
  refine anti_bound ?_ hn ?_
  · intro w
    have he := (hA x (hx.trans hb.le)).2.1 w
    simp only [standard_apply] at he
    rw [sub_apply,he,anti_standard,sub_apply,smul_sub]
    abel
  · intro i
    rw [hv.identity x hx i]
    simpa only [norm_iteratedFDeriv_zero] using hq i x (hx.trans hb.le) 0 le_rfl


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
