import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberCauchyTranslation
import NonlinearBKNMorphism.Geometry.ParallelTransport.FiberCauchyCutoff

/-! # A finite-direction Dolbeault homotopy with uniform bounds

The input can be nonclosed. The degree-one homotopy and the correction
from its curl obey the same recurrence, so their respective sup bounds
use only the input and only its curl. Directions outside the given frame
are unrestricted transverse parameters. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.LocalDolbeault

namespace NzLean.HolomorphicConnections.FiberHomotopy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [ProperSpace E]
  {ι : Type} {r b L : ℝ}
  (B : Box ι E) (c : Cut r b L) {x : E}

def update (i : ι) (u g : E → ℂ) :=
  T (b+r) (B.axis i) (propagated B c i u g)

/-- On the inner cylinder, integrating by parts removes the derivative
of the previous potential from the correction. -/
theorem improve_eq (a : ι → E → ℂ) (ha : ∀ j, ContDiff ℝ ∞ (a j))
    {u : E → ℂ} (hu : ContDiff ℝ ∞ u) (i : ι) (hx : ‖B.proj i x‖ ≤ r) :
    improve B c i a u x = update B c i u (a i) x := by
  let g := fun z => mask B c i z * residual B a u i z
  let h := fun z => mask B c i z * u z
  have sm : ContDiff ℝ ∞ g :=
    (mask_smooth B c i).mul (smooth_residual B a ha hu i)
  have sh : ContDiff ℝ ∞ h := (mask_smooth B c i).mul hu
  have hr := add_nonneg (c.small.le.trans c.gap.le) c.small.le
  have he : T (b+r) (B.axis i) (bar (B.axis i) h) x = u x := by
    rw [← bar_T sh,bar_T_self sh hr]
    · simp only [h,mask,c.one _ hx,one_mul]
    · intro z hz
      simp only [h,mask_outer B c hx z hz,zero_mul]
  change u x + T (b+r) (B.axis i) g x = _
  rw [← he, ← T_add (smooth_bar sh _).continuous sm.continuous]
  apply T_congr
  intro z
  unfold h g residual propagated
  rw [bar_mul (mask_smooth B c i) hu]
  ring

def Inner (r : ℝ) (l : List ι) (x : E) : Prop :=
  ∀ i ∈ l, ‖B.proj i x‖ ≤ r

/-- Stability under replacing a single fiber coordinate in the outer
polydisc. In particular any additional base variables may be restricted. -/
def Stable (b : ℝ) (Ω : Set E) : Prop :=
  ∀ i, ∀ x ∈ Ω, ∀ z : ℂ, ‖B.proj i (x + z • B.axis i)‖ ≤ b → x + z • B.axis i ∈ Ω

section Geometry
omit [ProperSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem stable_cylinder (Ω : Set E) (invariant : ∀ i, ∀ x ∈ Ω,
    ∀ z : ℂ, x + z • B.axis i ∈ Ω) :
    Stable B b {y | y ∈ Ω ∧ ∀ j, ‖B.proj j y‖ ≤ b} := by
  intro i x hx z hz
  refine ⟨invariant i x hx.1 z,?_⟩
  intro j
  by_cases eq : j = i
  · exact eq.symm ▸ hz
  · rw [map_add,map_smul,B.other j i eq,smul_zero,add_zero]
    exact hx.2 j

theorem inside_slice {l : List ι} {i : ι} (hx : Inner B r (i :: l) x)
    (hi : i ∉ l) (z : ℂ) : Inner B r l (x + z • B.axis i) := by
  intro j hj
  have hji : j ≠ i := by rintro rfl; exact hi hj
  rw [map_add,map_smul,B.other j i hji,smul_zero,add_zero]
  exact hx j (List.mem_cons_of_mem i hj)

end Geometry

variable [DecidableEq ι]

def correction (G : ι → ι → E → ℂ) : List ι → ι → E → ℂ
  | [], _ => fun _ => 0
  | i :: l, j => if i = j then fun _ => 0 else
      update B c i (correction G l j) (G i j)

omit [DecidableEq ι] in
theorem smooth_update {u g : E → ℂ} (hu : ContDiff ℝ ∞ u)
    (hg : ContDiff ℝ ∞ g) (i : ι) :
    ContDiff ℝ ∞ (update B c i u g) := by
  have sm := mask_smooth B c i
  exact smooth_T (((smooth_bar sm (B.axis i)).mul hu).add (sm.mul hg)) _ _

theorem smooth_correction (G : ι → ι → E → ℂ) (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (l : List ι) (j : ι) : ContDiff ℝ ∞ (correction B c G l j) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    rw [correction]
    split
    · exact contDiff_const
    · exact smooth_update B c ih (hG _ _) i

/-- The degree-one homotopy identity in each processed direction. -/
theorem homotopy (a : ι → E → ℂ) (ha : ∀ j, ContDiff ℝ ∞ (a j))
    {l : List ι} (hl : l.Nodup) (hx : Inner B r l x) {j : ι} (hj : j ∈ l) :
    residual B a (potential B c a l) j x = correction B c (curl B a) l j x := by
  induction l generalizing x with
  | nil => exact (List.not_mem_nil hj).elim
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hl
    have hm := hx i (by simp)
    have hu := smooth_potential B c a ha l
    rw [potential,correction]
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact residual_self B c a ha hu i hm
    · rw [ite_eq_right e,residual_next B c a ha hu e hm]
      have mem : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm e)
      apply T_congr
      intro z
      unfold propagated
      rw [ih hd (inside_slice B hx hi z) mem]

/-- One common growth factor per processed direction. -/
def factor (r b L : ℝ) := 1 + 2 * (b+r) * (1+L)

omit [ProperSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [DecidableEq ι] in
theorem factor_ge_one (c : Cut r b L) : 1 ≤ factor r b L := by
  have hr := add_nonneg (c.small.le.trans c.gap.le) c.small.le
  have hL := c.nonneg
  exact le_add_of_nonneg_right (by positivity)

section Bounds
variable {Ω : Set E} {M : ℝ}

omit [ProperSpace E] [DecidableEq ι] in
theorem update_bound (hΩ : Stable B b Ω) (hx : x ∈ Ω)
    (hM : 0 ≤ M) (i : ι) (k : ℕ) {u g : E → ℂ}
    (hu : ∀ z : ℂ, x + z • B.axis i ∈ Ω →
      ‖u (x + z • B.axis i)‖ ≤ factor r b L ^ k * M)
    (hg : ∀ y ∈ Ω, ‖g y‖ ≤ M) :
    ‖update B c i u g x‖ ≤ factor r b L ^ (k+1) * M := by
  have hr := add_nonneg (c.small.le.trans c.gap.le) c.small.le
  have hL := c.nonneg
  let N := factor r b L ^ k * M
  have mn : M ≤ N := le_mul_of_one_le_left hM (one_le_pow₀ (factor_ge_one c))
  have hn := hM.trans mn
  have key (z : ℂ) : ‖propagated B c i u g (x + z • B.axis i)‖ ≤ L * N + M := by
    let y := x + z • B.axis i
    by_cases h : ‖B.proj i y‖ ≤ b
    · have hy := hΩ i x hx z h
      have dm : ‖bar (B.axis i) (mask B c i) y‖ ≤ L := by
        rw [bar_mask B c,B.own]
        exact c.d _
      have um : ‖u y‖ ≤ N := hu z hy
      unfold propagated
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul dm um (norm_nonneg _) hL
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (c.bound _)).trans (hg _ hy)
    · obtain ⟨mz,dz⟩ := mask_off B c (lt_of_not_ge h)
      change ‖propagated B c i u g y‖ ≤ _
      simp only [propagated,mz,dz,zero_mul,zero_add,norm_zero]
      exact add_nonneg (mul_nonneg hL hn) hM
  refine (T_norm hr key).trans ?_
  calc
    _ ≤ 2 * (b+r) * (L * N + N) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl mn) (mul_nonneg zero_le_two hr)
    _ ≤ N + 2 * (b+r) * (L * N + N) := le_add_of_nonneg_left hn
    _ = factor r b L ^ (k+1) * M := by
      rw [pow_succ]
      unfold N factor
      ring

omit [DecidableEq ι] in
theorem potential_bound (hΩ : Stable B b Ω) (hM : 0 ≤ M)
    (a : ι → E → ℂ) (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ∀ j, ∀ y ∈ Ω, ‖a j y‖ ≤ M)
    {l : List ι} (hl : l.Nodup) (hx : x ∈ Ω) (h : Inner B r l x) :
    ‖potential B c a l x‖ ≤ factor r b L ^ l.length * M := by
  induction l generalizing x with
  | nil => simpa [potential] using hM
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hl
    rw [potential,improve_eq B c a ha (smooth_potential B c a ha l) i (h i (by simp))]
    exact update_bound B c hΩ hx hM i l.length
      (fun z hz => ih hd hz (inside_slice B h hi z)) (hb i)

omit [ProperSpace E] in
theorem correction_bound (hΩ : Stable B b Ω) (hM : 0 ≤ M)
    (G : ι → ι → E → ℂ) (hb : ∀ i j, ∀ y ∈ Ω, ‖G i j y‖ ≤ M)
    (l : List ι) (j : ι) (hx : x ∈ Ω) :
    ‖correction B c G l j x‖ ≤ factor r b L ^ l.length * M := by
  induction l generalizing x with
  | nil => simpa [correction] using hM
  | cons i l ih =>
    rw [correction]
    split
    · rw [norm_zero]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans (factor_ge_one c)) _) hM
    · exact update_bound B c hΩ hx hM i l.length (fun _ hz => ih hz) (hb i j)

end Bounds

section Linear

variable {a a' : ι → E → ℂ} {u u' g g' : E → ℂ}

omit [ProperSpace E] [DecidableEq ι] in
theorem improve_add (i : ι) (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (ha' : ∀ j, ContDiff ℝ ∞ (a' j)) (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u') :
    improve B c i (a + a') (u + u') = improve B c i a u + improve B c i a' u' := by
  have eq : (fun y => mask B c i y * residual B (a+a') (u+u') i y) =
      fun y => mask B c i y * residual B a u i y + mask B c i y * residual B a' u' i y := by
    funext y
    simp only [residual,bar,Pi.add_apply]
    rw [dbar_add (hu.differentiable (by simp) y) (hu'.differentiable (by simp) y)]
    ring
  have h1 := (mask_smooth B c i).mul (smooth_residual B a ha hu i)
  have h2 := (mask_smooth B c i).mul (smooth_residual B a' ha' hu' i)
  funext y
  simp only [improve,eq,Pi.add_apply]
  rw [T_add h1.continuous h2.continuous]
  abel

omit [ProperSpace E] [DecidableEq ι] in
theorem improve_smul (i : ι) (hu : ContDiff ℝ ∞ u) (a : ι → E → ℂ) (k : ℂ) :
    improve B c i (k • a) (k • u) = k • improve B c i a u := by
  have eq : (fun y => mask B c i y * residual B (k • a) (k • u) i y) =
      fun y => k • (mask B c i y * residual B a u i y) := by
    funext y
    simp only [residual,bar,Pi.smul_apply,dbar_const_smul (hu.differentiable (by simp) y),
      smul_eq_mul]
    ring
  funext y
  simp only [improve,eq,Pi.add_apply,Pi.smul_apply,T_smul,smul_add]

omit [DecidableEq ι] in
theorem potential_add (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (ha' : ∀ j, ContDiff ℝ ∞ (a' j)) (l : List ι) :
    potential B c (a + a') l = potential B c a l + potential B c a' l := by
  induction l with
  | nil => funext y; simp [potential]
  | cons i l ih =>
    simp only [potential,ih]
    exact improve_add B c i ha ha' (smooth_potential B c a ha l)
      (smooth_potential B c a' ha' l)

omit [DecidableEq ι] in
theorem potential_smul (ha : ∀ j, ContDiff ℝ ∞ (a j)) (k : ℂ) (l : List ι) :
    potential B c (k • a) l = k • potential B c a l := by
  induction l with
  | nil => funext y; simp [potential]
  | cons i l ih =>
    simp only [potential,ih]
    exact improve_smul B c i (smooth_potential B c a ha l) a k

omit [ProperSpace E] [DecidableEq ι] in
theorem update_add (i : ι) (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u')
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') :
    update B c i (u+u') (g+g') = update B c i u g + update B c i u' g' := by
  have eq : propagated B c i (u+u') (g+g') =
      fun y => propagated B c i u g y + propagated B c i u' g' y := by
    funext y
    simp only [propagated,Pi.add_apply]
    ring
  have sm := mask_smooth B c i
  have h {u g : E → ℂ} (hu : ContDiff ℝ ∞ u) (hg : ContDiff ℝ ∞ g) :
      Continuous (propagated B c i u g) :=
    (((smooth_bar sm (B.axis i)).mul hu).add (sm.mul hg)).continuous
  unfold update
  rw [eq]
  exact funext (T_add (h hu hg) (h hu' hg') _ _)

omit [ProperSpace E] [DecidableEq ι] in
theorem update_smul (i : ι) (k : ℂ) (u g : E → ℂ) :
    update B c i (k • u) (k • g) = k • update B c i u g := by
  have eq : propagated B c i (k • u) (k • g) =
      fun y => k • propagated B c i u g y := by
    funext y
    simp only [propagated,Pi.smul_apply,smul_eq_mul]
    ring
  unfold update
  rw [eq]
  exact funext (T_smul k _ _)

variable {G G' : ι → ι → E → ℂ}

theorem correction_add (hG : ∀ i j, ContDiff ℝ ∞ (G i j))
    (hG' : ∀ i j, ContDiff ℝ ∞ (G' i j)) (l : List ι) :
    correction B c (G+G') l = correction B c G l + correction B c G' l := by
  induction l with
  | nil => funext j y; simp [correction]
  | cons i l ih =>
    funext j
    simp only [correction,ih,Pi.add_apply]
    split
    · funext y; simp
    · exact update_add B c i (smooth_correction B c G hG l j)
        (smooth_correction B c G' hG' l j) (hG i j) (hG' i j)

omit [ProperSpace E] in
theorem correction_smul (k : ℂ) (G : ι → ι → E → ℂ) (l : List ι) :
    correction B c (k • G) l = k • correction B c G l := by
  induction l with
  | nil => funext j y; simp [correction]
  | cons i l ih =>
    funext j
    simp only [correction,ih,Pi.smul_apply]
    split
    · funext y; simp
    · exact update_smul B c i k _ _

end Linear

/-- A quantitative homotopy on a finite list of vertical directions.
The estimates are separate. No bound for any derivative is used to
estimate the operator acting on the one-form. -/
structure Homotopy (B : Box ι E) (r b L : ℝ) (l : List ι)
    (P : (ι → E → ℂ) → E → ℂ) (Q : (ι → ι → E → ℂ) → ι → E → ℂ) : Prop where
  smoothP : ∀ a, (∀ i, ContDiff ℝ ∞ (a i)) → ContDiff ℝ ∞ (P a)
  smoothQ : ∀ G, (∀ i j, ContDiff ℝ ∞ (G i j)) → ∀ j, ContDiff ℝ ∞ (Q G j)
  addP : ∀ a a', (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, ContDiff ℝ ∞ (a' i)) →
    P (a+a') = P a + P a'
  smulP : ∀ (k : ℂ) a, (∀ i, ContDiff ℝ ∞ (a i)) → P (k • a) = k • P a
  addQ : ∀ G G', (∀ i j, ContDiff ℝ ∞ (G i j)) → (∀ i j, ContDiff ℝ ∞ (G' i j)) →
    Q (G+G') = Q G + Q G'
  smulQ : ∀ (k : ℂ) G, Q (k • G) = k • Q G
  identity : ∀ a, (∀ i, ContDiff ℝ ∞ (a i)) → ∀ x, Inner B r l x → ∀ j ∈ l,
    bar (B.axis j) (P a) x + Q (curl B a) j x = a j x
  estimateP : ∀ Ω, Stable B b Ω → ∀ M : ℝ, 0 ≤ M →
    ∀ a, (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, ∀ y ∈ Ω, ‖a i y‖ ≤ M) →
      ∀ x ∈ Ω, Inner B r l x → ‖P a x‖ ≤ factor r b L ^ l.length * M
  estimateQ : ∀ Ω, Stable B b Ω → ∀ M : ℝ, 0 ≤ M →
    ∀ G, (∀ i j, ∀ y ∈ Ω, ‖G i j y‖ ≤ M) →
      ∀ j, ∀ x ∈ Ω, ‖Q G j x‖ ≤ factor r b L ^ l.length * M

theorem homotopy_pair (l : List ι) (hl : l.Nodup) :
    Homotopy B r b L l (fun a => potential B c a l)
      (fun G => correction B c G l) where
  smoothP a ha := smooth_potential B c a ha l
  smoothQ G hG := smooth_correction B c G hG l
  addP _ _ ha ha' := potential_add B c ha ha' l
  smulP k _ ha := potential_smul B c ha k l
  addQ _ _ hG hG' := correction_add B c hG hG' l
  smulQ k G := correction_smul B c k G l
  identity a ha x hx j hj := by
    have eq := homotopy B c a ha hl hx hj
    unfold residual at eq
    rw [← eq]
    abel
  estimateP _ hΩ _ hM a ha hb _ hx h := potential_bound B c hΩ hM a ha hb hl hx h
  estimateQ _ hΩ _ hM G hb j _ hx := correction_bound B c hΩ hM G hb l j hx

/-- Uniform finite-direction Dolbeault homotopy for possibly nonclosed
forms. For radii r < b the sup bounds are polynomial in the inverse
boundary gap. The constant is independent of the dimension. -/
theorem fiberDolbeaultHomotopy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r b : ℝ), 0 < r → r < b →
      ∀ (ι E : Type) [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [ProperSpace E]
        (B : Box ι E) (l : List ι), l.Nodup →
        ∃ P Q, Homotopy B r b (C / (b-r)) l P Q := by
  obtain ⟨C,hn,hC⟩ := cutoff_bound
  refine ⟨C,hn,?_⟩
  intro r b hr hb ι E _ _ _ _ _ _ B l hl
  obtain ⟨χ,smooth,bound,one,zero,d⟩ := hC r b hr hb
  let c : Cut r b (C/(b-r)) :=
    ⟨χ,smooth,bound,one,zero,d,hr,hb,div_nonneg hn (sub_nonneg.mpr hb.le)⟩
  exact ⟨_,_,homotopy_pair B c l hl⟩

end NzLean.HolomorphicConnections.FiberHomotopy
end
