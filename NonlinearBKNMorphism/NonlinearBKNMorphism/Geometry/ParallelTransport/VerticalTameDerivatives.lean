import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalControlledImage
import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberScaledInverse

noncomputable section
open Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami

open NzLean.HolomorphicConnections.FiberSmoothing

section Elementary

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f : E → F} {g : E → G}

theorem jet_post_linear (hf : ContDiffAt ℝ ∞ f x) {L : F →L[ℝ] G}
    (hl : ‖L‖ ≤ 1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (L ∘ f) x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  rw [L.iteratedFDeriv_comp_left hf (by simp)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hl)

theorem norm_inl (F G : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] : ‖inl ℝ F G‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one (fun y => ?_)
  change ‖(y,(0:G))‖ ≤ _
  simp [Prod.norm_def]

theorem norm_inr (F G : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] : ‖inr ℝ F G‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one (fun y => ?_)
  change ‖((0:F),y)‖ ≤ _
  simp [Prod.norm_def]

theorem jet_prod (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => (f y,g y)) x‖ ≤
      ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k g x‖ := by
  let L := inl ℝ F G
  let R := inr ℝ F G
  have eq : (fun y => (f y,g y)) = (L ∘ f) + (R ∘ g) := by
    ext y <;> simp [L,R]
  rw [eq,iteratedFDeriv_add_apply ((L.contDiff.contDiffAt.comp x hf).of_le (by simp))
    ((R.contDiff.contDiffAt.comp x hg).of_le (by simp))]
  exact (norm_add_le _ _).trans
    (add_le_add (jet_post_linear hf (norm_inl F G) _) (jet_post_linear hg (norm_inr F G) _))

theorem jet_id (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ (k+1) (_root_.id : E → E) x‖ ≤ 1 := by
  rw [←norm_iteratedFDeriv_fderiv,
    show fderiv ℝ (_root_.id : E → E) = fun _ => ContinuousLinearMap.id ℝ E from
      funext (fun _ => fderiv_id)]
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]; exact norm_id_le
  | succ k => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; exact zero_le_one

end Elementary

variable {m n : ℕ} {x : TotalModel n m} {u : TotalModel n m → Coord m}
    {A : Field n m} {a d p : ℝ} {k : ℕ}

def observe (m : ℕ) (z : EndR m × EndR m) : EndR m :=
  (residue (standard m) z.1 z.2).comp (shift (error (standard m) z.1 z.2)).inverse

def matrixBox (m : ℕ) : Set (EndR m × EndR m) :=
  closedBall 0 1 ×ˢ closedBall 0 (1/4)

theorem observe_smooth (z : EndR m × EndR m) (hz : z ∈ matrixBox m) :
    ContDiffAt ℝ ∞ (observe m) z := by
  have ha : ‖z.1‖ ≤ 1 := by simpa [mem_closedBall] using hz.1
  have hd : ‖z.2‖ ≤ 1/4 := by simpa [mem_closedBall] using hz.2
  have bd : ‖error (standard m) z.1 z.2‖ ≤ 1/2 := by
    have h := mul_le_mul (standard_factor m) hd (norm_nonneg _) zero_le_two
    exact (error_bound ha _ _).trans ((parts_bound _ _).trans (h.trans (by norm_num)))
  have hi := (shift_inverse bd).1
  have hf : ContDiffAt ℝ ∞ (Prod.fst : EndR m × EndR m → EndR m) z := contDiffAt_fst
  have hc := (holCLM m).contDiff.contDiffAt.comp z (contDiffAt_snd (p := z) (n := ∞))
  have hw := (antiCLM m).contDiff.contDiffAt.comp z (contDiffAt_snd (p := z) (n := ∞))
  have hg : ContDiffAt ℝ ∞
      (fun y : EndR m × EndR m => shift (error (standard m) y.1 y.2)) z :=
    contDiffAt_const.add (hc.add (hw.clm_comp hf))
  have hv := hi.contDiffAt_map_inverse.comp z hg
  exact ((hf.add hw).add (hc.clm_comp hf)).clm_comp hv

def pairField (A : Field n m) (u : TotalModel n m → Coord m)
    (x : TotalModel n m) := (A x, delta u x)

theorem delta_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (delta u) :=
  (extractD n m).contDiff.comp (contDiff_infty_iff_fderiv.mp hu).2

theorem pair_bound (hA : ContDiffAt ℝ ∞ A x) (hu : ContDiff ℝ ∞ u)
    (ha : JetAt k a A x) (hd : JetAt (k+1) a u x) :
    ‖iteratedFDeriv ℝ k (pairField A u) x‖ ≤ 2*a := by
  have h := jet_post_linear (x := x) (contDiff_infty_iff_fderiv.mp hu).2.contDiffAt
    (norm_extractD n m) k
  rw [norm_iteratedFDeriv_fderiv] at h
  rw [two_mul]
  exact (jet_prod hA (delta_smooth hu).contDiffAt k).trans
    (add_le_add (ha _ le_rfl) (h.trans (hd _ le_rfl)))

theorem forward_eq (u : TotalModel n m → Coord m) :
    over (corrected u) = _root_.id - (inr ℝ (Coord n) (Coord m) ∘ u) := by
  ext x <;> simp [over,corrected]

theorem forward_smooth (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (over (corrected u)) := by
  rw [forward_eq]
  exact contDiff_id.sub ((inr ℝ (Coord n) (Coord m)).contDiff.comp hu)

theorem forward_bound (hu : ContDiff ℝ ∞ u)
    (hd : JetAt (k+1) a u x) (ha : 1 ≤ a) :
    ‖iteratedFDeriv ℝ (k+1) (over (corrected u)) x‖ ≤ 2*a := by
  rw [forward_eq,iteratedFDeriv_sub_apply contDiffAt_id
    (((inr ℝ (Coord n) (Coord m)).contDiff.comp hu).of_le (by simp)).contDiffAt,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((jet_id _ _).trans ha)
    ((jet_post_linear hu.contDiffAt (norm_inr (Coord n) (Coord m)) _).trans (hd _ le_rfl)))

theorem forward_near (hu : ContDiff ℝ ∞ u) (hd : JetAt 2 d u x) (h : d ≤ 1/4) :
    ‖fderiv ℝ (over (corrected u)) x - ContinuousLinearMap.id ℝ (TotalModel n m)‖ ≤ 1/2 := by
  let L := inr ℝ (Coord n) (Coord m)
  have hf := L.hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt
  rw [forward_eq,((hasFDerivAt_id x).sub hf).fderiv,sub_right_comm,sub_self,
    zero_sub,norm_neg]
  have hk := hd 1 (by decide)
  rw [norm_iteratedFDeriv_one] at hk
  exact (L.opNorm_comp_le _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_inr (Coord n) (Coord m))).trans (hk.trans (by linarith)))


set_option maxHeartbeats 2400000

/-- High-order change-of-coordinates estimate at a given interior scale. -/
theorem vertical_at_scale (n m k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (U : Set (TotalModel n m)) (J : Field n m) (u : TotalModel n m → Coord m)
        (e : OpenPartialHomeomorph (TotalModel n m) (TotalModel n m))
        (s r a d p t : ℝ), IsOpen U → closedBall 0 r ⊆ U →
      ContDiffOn ℝ ∞ (coeff J) U → ContDiff ℝ ∞ u →
      ControlledImage s r a d p J u e → d ≤ 1/4 → a ≤ 1 →
      0 < t → t ≤ 1 → (k:ℝ)^2*t + (s+d) ≤ r →
      (∀ y ∈ closedBall (0:TotalModel n m) r, JetAt 1 a (coeff J) y) →
      (∀ y ∈ closedBall (0:TotalModel n m) r, JetAt 2 d u y) →
      (∀ y ∈ closedBall (0:TotalModel n m) r, JetAt (k+1) (1/t^k) (coeff J) y) →
      (∀ y ∈ closedBall (0:TotalModel n m) r, JetAt (k+2) (1/t^k) u y) →
      ∀ x ∈ closedBall 0 s, JetAt (k+1) (C/t^k) (coeff (transported J u e)) x := by
  have hc : IsCompact (matrixBox m) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨C,hC,H⟩ := fiberInteriorCalculus (TotalModel n m) (EndR m × EndR m) (EndR m) (matrixBox m) (observe m) hc
    observe_smooth k 2 one_le_two
  refine ⟨C,hC,?_⟩
  intro U J u e s r a d p t ho hr hs hu him hd ha ht ht' ht₀ j₁ j₂ j₃ j₄ x hx
  have hy := him.covered hx
  have hsub : closedBall (e.symm x) ((k:ℝ)^2*t) ⊆ closedBall 0 r := by
    refine closedBall_subset_closedBall' (le_trans (add_le_add le_rfl ?_) ht₀)
    rw [dist_zero_right,add_comm]
    exact (norm_le_norm_sub_add (e.symm x) x).trans
      (add_le_add (him.displacement x hy) (by simpa [mem_closedBall] using hx))
  have hz := hsub (mem_closedBall_self (by positivity))
  have hpair : pairField (coeff J) u (e.symm x) ∈ matrixBox m :=
    ⟨by rw [mem_closedBall,dist_zero_right]; exact (jet_one.mp (j₁ _ hz)).1.trans ha,
      by rw [mem_closedBall,dist_zero_right]
         exact (jet_one.mp (delta_bound hu (j₂ _ hz)).2).1.trans hd⟩
  have he : over (corrected u) ∘ e.symm =ᶠ[𝓝 x] _root_.id := by
    rw [← him.forward]
    filter_upwards [e.open_target.mem_nhds hy] with y h using e.right_inv h
  have hsm : ContDiffOn ℝ ∞ (pairField (coeff J) u) U :=
    hs.prodMk (delta_smooth hu).contDiffOn
  have a₁ : 1 ≤ 1/t^k := (one_le_div (by positivity)).mpr (pow_le_one₀ ht.le ht')
  have e₁ (y) (h : y ∈ closedBall (0:TotalModel n m) r) : JetAt 1 1 u y :=
    fun i hi => (j₂ y h i (by omega)).trans (by linarith)
  obtain ⟨h₀,h₁⟩ := H _ _ (isCompact_closedBall _ _) ho hr _ _ _ x t ht ht'
    hsm (forward_smooth hu).contDiffOn (him.inverseSmooth _ hy) he
    (forward_near hu (j₂ _ hz) hd) hpair hsub
    (fun y h => by
      simpa using pair_bound (hs.contDiffAt (ho.mem_nhds (hr h))) hu
        ((j₁ y h).raise ha) ((j₂ y h).raise (by linarith : d ≤ 1)))
    (fun y h => by
      simpa [div_eq_mul_inv] using pair_bound (hs.contDiffAt (ho.mem_nhds (hr h))) hu
        (j₃ y h) (j₄ y h))
    (fun y h => by
      simpa using forward_bound hu (k := 0) (e₁ y h) le_rfl)
    (fun y h => by
      simpa [div_eq_mul_inv] using
        forward_bound hu (k := k) (x := y) (fun i hi => j₄ y h i (by omega)) a₁)
  have agr : observe m ∘ pairField (coeff J) u ∘ e.symm =ᶠ[𝓝 x]
      coeff (transported J u e) := by
    filter_upwards [e.open_target.mem_nhds hy] with y h using (him.formula y h).symm
  refine JetAt.congr ?_ agr
  intro i hi
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact h₀.trans (le_div_self (by positivity) (by positivity) (pow_le_one₀ ht.le ht'))
  | succ i =>
    have hi' := Nat.le_of_succ_le_succ hi
    exact (h₁ i hi').trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one ht.le ht' hi'))


end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
