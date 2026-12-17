import ComplexFiberBundle.Topology.Surfaces.SurfaceMonotoneBranches

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {K : Set ℂ} {B : Set Branch} {c : ℂ} {r a b : ℝ}

/-- Vertical lines through endpoints include all vertical branches.
The two outermost lines contain the horizontal extrema of the disk. -/
def slices (c : ℂ) (r : ℝ) (B : Set Branch) : Set ℝ :=
  (fun p : Branch => p.abscissa p.a) '' B ∪
  (fun p : Branch => p.abscissa p.b) '' B ∪ {c.re-r,c.re+r}

lemma slices_finite (c : ℂ) (r : ℝ) (h : B.Finite) : (slices c r B).Finite :=
  ((h.image _).union (h.image _)).union ((finite_singleton _).insert _)

def active (B : Set Branch) (a b : ℝ) : Set Branch :=
  {p ∈ B | p.Moves ∧ Icc a b ⊆ p.abscissa '' Icc p.a p.b}

lemma active_of_body (h : CutTrace K B) (g : Gap (slices c r B) a b)
    {z : ℂ} (hz : z.re ∈ Ioo a b) {p : Branch} (hp : p ∈ B) (hb : z ∈ p.body) :
    p ∈ active B a b := by
  have l := g.clean (p.abscissa p.a) (Or.inl (Or.inl ⟨p,hp,rfl⟩))
  have m := g.clean (p.abscissa p.b) (Or.inl (Or.inr ⟨p,hp,rfl⟩))
  obtain ⟨t,ht,rfl⟩ := hb
  change a < p.abscissa t ∧ p.abscissa t < b at hz
  have e := h.regular p hp
  rcases e.projection with he|⟨k,hk⟩
  · refine ⟨hp,he,?_⟩
    have hi : p.abscissa '' Icc p.a p.b = uIcc (p.abscissa p.a) (p.abscissa p.b) :=
      curve_proj e.lt e.analytic.continuousOn he
    have hm := hi ▸ (show p.abscissa t ∈ p.abscissa '' Icc p.a p.b from ⟨t,ht,rfl⟩)
    rw [hi]
    rcases le_total (p.abscissa p.a) (p.abscissa p.b) with h₁|h₁
    · rw [uIcc_of_le h₁] at hm ⊢
      exact Icc_subset_Icc (l.resolve_right (not_le.mpr (hm.1.trans_lt hz.2)))
        (m.resolve_left (not_le.mpr (hz.1.trans_le hm.2)))
    · rw [uIcc_of_ge h₁] at hm ⊢
      exact Icc_subset_Icc (m.resolve_right (not_le.mpr (hm.1.trans_lt hz.2)))
        (l.resolve_left (not_le.mpr (hz.1.trans_le hm.2)))
  · rw [hk _ (left_mem_Icc.mpr e.lt.le),← hk _ ht] at l
    exact (l.elim (not_le.mpr hz.1) (not_le.mpr hz.2)).elim

/-- Over an open vertical slab the entire arrangement is given by
a finite family of disjoint graphs, each extending to both ends. -/
theorem slab_graphs (h : CutTrace K B) (g : Gap (slices c r B) a b) :
    ∃ f : ↥(active B a b) → ℝ → ℝ, (∀ i, ContinuousOn (f i) (Icc a b)) ∧
      (∀ t ∈ Ioo a b, Function.Injective (fun i => f i t)) ∧
      (∀ z : ℂ, z.re ∈ Ioo a b → (z ∈ K ↔ ∃ i, z.im = f i z.re)) ∧
      ∀ i, ∀ t ∈ Icc a b, (⟨t, f i t⟩ : ℂ) ∈ K := by
  choose f hf he hi using fun i : ↥(active B a b) => curve_as_graph
    (h.regular i.val i.property.1).analytic.continuousOn i.property.2.1 i.property.2.2
  refine ⟨f,hf,?_,?_,?_⟩
  · intro t ht i j e
    exact Subtype.ext (h.separate i.val i.property.1 j.val j.property.1 _ (hi i t ht)
      ((he j t (Ioo_subset_Icc_self ht) _).mpr e))
  · intro z hz
    rw [h.cover]
    constructor
    · intro hk
      obtain ⟨p,hp,hz'⟩ := mem_iUnion₂.mp hk
      let i : ↥(active B a b) := ⟨p,active_of_body h g hz hp hz'⟩
      exact ⟨i,(he i _ (Ioo_subset_Icc_self hz) z.im).mp hz'⟩
    · rintro ⟨i,hi⟩
      exact mem_iUnion₂.mpr ⟨i.val,i.property.1,(he i _ (Ioo_subset_Icc_self hz) _).mpr hi⟩
  · intro i t ht
    rw [h.cover]
    exact mem_iUnion₂.mpr ⟨i.val,i.property.1,(he i t ht _).mpr rfl⟩

lemma ball_re {z : ℂ} (hz : z ∈ ball c r) : z.re ∈ Ioo (c.re-r) (c.re+r) := by
  have h := (Complex.abs_re_le_norm (z-c)).trans_lt
    (show ‖z-c‖ < r by rw [← dist_eq_norm]; exact hz)
  rw [Complex.sub_re,abs_lt] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma dist_sq (v w : ℂ) : dist v w ^ 2 = (v.re-w.re)^2 + (v.im-w.im)^2 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

lemma vertical_bounds {z : ℂ} (hz : z ∈ ball c r) :
    ∃ u v : ℝ, u < z.im ∧ z.im < v ∧
      (⟨z.re,u⟩ : ℂ) ∈ sphere c r ∧ (⟨z.re,v⟩ : ℂ) ∈ sphere c r := by
  have hd : dist z c < r := hz
  have hr := lt_of_le_of_lt dist_nonneg hd
  let R := r^2 - (z.re-c.re)^2
  have hh : (z.im-c.im)^2 < R := by
    unfold R
    nlinarith [dist_sq z c,dist_nonneg (x := z) (y := c)]
  have hs : 0 < R := (sq_nonneg _).trans_lt hh
  have hm := Real.sq_sqrt hs.le
  have hp := Real.sqrt_pos.mpr hs
  have hx : |z.im-c.im| < Real.sqrt R := by
    nlinarith [sq_abs (z.im-c.im)]
  rw [abs_lt] at hx
  refine ⟨c.im - Real.sqrt R,c.im + Real.sqrt R,by linarith [hx.1],by linarith [hx.2],?_,?_⟩
  · apply (sq_eq_sq₀ dist_nonneg hr.le).mp
    rw [dist_sq]
    dsimp
    unfold R at *
    nlinarith
  · apply (sq_eq_sq₀ dist_nonneg hr.le).mp
    rw [dist_sq]
    dsimp
    unfold R at *
    nlinarith

lemma vertical_inside {z : ℂ} {u v : ℝ} (hu : (⟨z.re,u⟩ : ℂ) ∈ closedBall c r)
    (hv : (⟨z.re,v⟩ : ℂ) ∈ closedBall c r) (h : z.im ∈ Icc u v) : z ∈ closedBall c r := by
  rw [mem_closedBall] at hu hv ⊢
  have hr := dist_nonneg.trans hu
  apply le_of_sq_le_sq _ hr
  rw [dist_sq]
  rcases le_total z.im c.im with he|he
  · have hu' := pow_le_pow_left₀ dist_nonneg hu 2
    rw [dist_sq] at hu'
    dsimp at hu'
    nlinarith [h.1]
  · have hv' := pow_le_pow_left₀ dist_nonneg hv 2
    rw [dist_sq] at hv'
    dsimp at hv'
    nlinarith [h.2]

lemma disk_cover_of_slabs {W : Set ℂ} (hr : 0 < r) (hb : B.Finite) (hc : IsClosed W)
    (h : ∀ a b, Gap (slices c r B) a b → ∀ z ∈ ball c r, z.re ∈ Ioo a b → z ∈ W) :
    closedBall c r ⊆ W := by
  rw [← closure_ball c hr.ne']
  apply closure_minimal _ hc
  intro z hz
  apply hc.closure_subset
  rw [mem_closure_iff_nhds]
  intro T hT
  let P := fun x : ℝ => z + (↑(x - z.re) : ℂ)
  have hp : Tendsto P (𝓝 z.re) (𝓝 z) := by
    have hP : P z.re = z := by simp [P]
    have hP' : Continuous P := continuous_const.add (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
    simpa only [hP] using hP'.tendsto z.re
  have hf := slices_finite c r hb
  obtain ⟨x,hx,h₁,h₂⟩ := (hf.countable.dense_compl ℝ).inter_nhds_nonempty
    (hp (inter_mem hT (isOpen_ball.mem_nhds hz)))
  have ex : (P x).re = x := by simp [P]
  have hl := ball_re (show P x ∈ ball c r from h₂)
  have hl' : c.re-r ∈ slices c r B := Or.inr (by simp)
  have hr' : c.re+r ∈ slices c r B := Or.inr (by simp)
  obtain ⟨a,b,g,ht⟩ := gap_cover hf hl' hr' (Ioo_subset_Ico_self hl)
  have hne : a ≠ (P x).re := by
    intro e
    rw [ex] at e
    exact hx (e ▸ g.left)
  exact ⟨P x,h₁,h _ _ g _ h₂ ⟨ht.1.lt_of_ne hne,ht.2⟩⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
