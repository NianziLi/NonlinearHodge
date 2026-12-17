import ComplexFiberBundle.Geometry.HodgeVariation.PolarizedHorizontal

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k


variable (X : FamilyEnd k) (Y : (FamilyEnd k)ˣ) (X' : FamilyEnd k) (Y' : (FamilyEnd k)ˣ)
    (T : ((Fin k → ℝ) × (Fin k → ℝ)) ≃L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)))

def logs : C ≃ₗ[ℝ] C where
  toFun z := join (T (re z)) (T (im z))
  invFun z := join (T.symm (re z)) (T.symm (im z))
  left_inv z := by simp
  right_inv z := by simp
  map_add' a b := by simp only [map_add]; rfl
  map_smul' c a := by simp only [map_smul]; rfl

@[simp] theorem re_logs (z : C) : re (logs T z) = T (re z) := rfl
@[simp] theorem im_logs (z : C) : im (logs T z) = T (im z) := rfl

theorem parts_ext {a b : C} (hr : re a = re b) (hi : im a = im b) : a = b := by
  exact (join_parts a).symm.trans (by rw [hr,hi,join_parts])

theorem logs_B (z : C) : logs T (B z) = B (logs T z) := by
  apply parts_ext <;> simp

def frame : C ≃ₗ[ℝ] C :=
  (logCoord X Y).trans ((logs T).trans (logCoord X' Y').symm)

theorem frame_log (z : C) :
    logCoord X' Y' (frame X Y X' Y' T z) = logs T (logCoord X Y z) :=
  LinearEquiv.apply_symm_apply _ _

theorem frame_A (z : C) : frame X Y X' Y' T (A Y z) = A Y' (frame X Y X' Y' T z) := by
  apply (logCoord X' Y').injective
  rw [frame_log,log_A,logs_B,log_A,frame_log]

theorem frame_B (h : ∀ e : H, T (J X Y e) = J X' Y' (T e)) (z : C) :
    frame X Y X' Y' T (B z) = B (frame X Y X' Y' T z) := by
  apply (logCoord X' Y').injective
  apply parts_ext
  · rw [frame_log,re_logs,log_re_B,log_re_B,frame_log,re_logs,h]
  · rw [frame_log,im_logs,log_im_B,log_im_B,frame_log,im_logs,map_neg,h]

theorem frame_beta (h : ∀ e : H, T (J X Y e) = J X' Y' (T e)) (z : C) :
    frame X Y X' Y' T (beta Y z) = beta Y' (frame X Y X' Y' T z) := by
  change frame X Y X' Y' T ((Real.sqrt 2)⁻¹ • (z + A Y (B z))) = _
  rw [map_smul,map_add,frame_A,frame_B X Y X' Y' T h]
  rfl

variable (S S' : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)

theorem frame_metric (h : ∀ e : H, T (J X Y e) = J X' Y' (T e))
    (hs : ∀ e f : H, S' (T e) (T f) = S e f) (z w : C) :
    metric X' Y' S' (frame X Y X' Y' T z) (frame X Y X' Y' T w) = metric X Y S z w := by
  simp only [metric,logMetric,hodge,frame_log,re_logs,im_logs,ContinuousLinearMap.comp_apply,
    ← h,hs]

variable (π π' : E → MarkedPeriodMatrix k) (b : E)

def ChangeNear : Prop :=
  ∀ᶠ s in 𝓝 b, ∃ y y' : Lˣ, (periodMatrixParts (π s)).2 = y.val ∧
    (periodMatrixParts (π' s)).2 = y'.val ∧ ∀ e : H,
      T (J (periodMatrixParts (π s)).1 y e) = J (periodMatrixParts (π' s)).1 y' (T e)

omit [NormedSpace ℂ E] in
theorem change_at (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hy' : (periodMatrixParts (π' b)).2 = Y'.val) (hn : ChangeNear T π π' b) (e : H) :
    T (J (periodMatrixParts (π b)).1 Y e) = J (periodMatrixParts (π' b)).1 Y' (T e) := by
  obtain ⟨y,y',he,he',h⟩ := hn.self_of_nhds
  rw [show Y = y from Units.ext (hy.symm.trans he),
    show Y' = y' from Units.ext (hy'.symm.trans he'),h]

omit [NormedSpace ℂ E] in
theorem change_potential (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hy' : (periodMatrixParts (π' b)).2 = Y'.val) (hn : ChangeNear T π π' b)
    (hs : ∀ e f : H, S' (T e) (T f) = S e f) (z : C) :
    potential π' S' b (logs T z) = potential π S b z := by
  rw [potential,potential,im_logs,block_at π' b Y' hy',block_at π b Y hy,
    ← change_at Y Y' T π π' b hy hy' hn,hs]

theorem change_block (hπ : DifferentiableAt ℂ π b) (hπ' : DifferentiableAt ℂ π' b)
    (hy : (periodMatrixParts (π b)).2 = Y.val) (hy' : (periodMatrixParts (π' b)).2 = Y'.val)
    (hn : ChangeNear T π π' b) (e : H) (u : E) :
    T (swap (fderiv ℝ (block π e) b u)) = swap (fderiv ℝ (block π' (T e)) b u) := by
  have he : (T.toContinuousLinearMap.comp swap) ∘ block π e =ᶠ[𝓝 b] swap ∘ block π' (T e) := by
    filter_upwards [hn] with s hs
    obtain ⟨y,y',ha,ha',h⟩ := hs
    change T (swap (block π e s)) = swap (block π' (T e) s)
    rw [block_at π s y ha,block_at π' s y' ha',h]
  have h := (T.toContinuousLinearMap.comp swap).hasFDerivAt.comp b
    (block_derivative π b Y hπ hy e).hasFDerivAt
  have h' := swap.hasFDerivAt.comp b (block_derivative π' b Y' hπ' hy' (T e)).hasFDerivAt
  exact DFunLike.congr_fun (h.unique (h'.congr_of_eventuallyEq he)) u

theorem J_injective : Function.Injective (J X Y) := by
  intro v w e
  have he := congrArg (J X Y) e
  rwa [J_sq,J_sq,neg_inj] at he

theorem change_correction (hπ : DifferentiableAt ℂ π b) (hπ' : DifferentiableAt ℂ π' b)
    (hy : (periodMatrixParts (π b)).2 = Y.val) (hy' : (periodMatrixParts (π' b)).2 = Y'.val)
    (hn : ChangeNear T π π' b) (u : E) (z : C) :
    logs T (correction π b Y u z) = correction π' b Y' u (logs T z) := by
  have h := change_at Y Y' T π π' b hy hy' hn
  have hf := change_block Y Y' T π π' b hπ hπ' hy hy' hn
  have h₁ := correction_eq π b Y u z
  have h₂ := correction_eq π' b Y' u (logs T z)
  apply parts_ext <;> apply J_injective (periodMatrixParts (π' b)).1 Y'
  · rw [re_logs,← h,h₁.1,h₂.1,map_neg,hf,im_logs]
  · rw [im_logs,← h,h₁.2,h₂.2,map_neg,hf,im_logs]

theorem change_twist (hπ : DifferentiableAt ℂ π b) (hπ' : DifferentiableAt ℂ π' b)
    (hy : (periodMatrixParts (π b)).2 = Y.val) (hy' : (periodMatrixParts (π' b)).2 = Y'.val)
    (hn : ChangeNear T π π' b) (u : E) (z : C) :
    let F := frame (periodMatrixParts (π b)).1 Y (periodMatrixParts (π' b)).1 Y' T
    let z' := logs T z
    F (difference π b u Y z) = difference π' b u Y' z' ∧
    F (theta π b u z) = theta π' b u z' ∧
    F (complexCotangentEquiv.symm (cotangentAntiholomorphicGM π b u z)) =
      complexCotangentEquiv.symm (cotangentAntiholomorphicGM π' b u z') ∧
    ∀ v, F (beta Y v) = beta Y' (F v) := by
  intro F z'
  let X := (periodMatrixParts (π b)).1
  let X' := (periodMatrixParts (π' b)).1
  have ht := change_at Y Y' T π π' b hy hy' hn
  have hd : F (difference π b u Y z) = difference π' b u Y' z' := by
    change F (-(logCoord X Y).symm (correction π b Y u z)) =
      -(logCoord X' Y').symm (correction π' b Y' u (logs T z))
    rw [map_neg,← change_correction Y Y' T π π' b hπ hπ' hy hy' hn]
    change -(logCoord X' Y').symm (logs T
      (logCoord X Y ((logCoord X Y).symm (correction π b Y u z)))) = _
    rw [LinearEquiv.apply_symm_apply]
  have hb : ∀ v, F (beta Y v) = beta Y' (F v) := frame_beta X Y X' Y' T ht
  have hr := (local_twist π b u Y hπ hy z).2.2
  have hr' := (local_twist π' b u Y' hπ' hy' z').2.2
  have e : F (theta π b u z) = theta π' b u z' := by
    rw [← hr.2.2,← hr'.2.2,map_smul,hb,hd]
  refine ⟨hd,e,?_,hb⟩
  rw [hr.1,hr'.1]
  have ha : ∀ v, F (A Y v) = A Y' (F v) := frame_A X Y X' Y' T
  have hc : ∀ v, F (B v) = B (F v) := frame_B X Y X' Y' T ht
  rw [hc,ha,e]


end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
