import ComplexFiberBundle.Geometry.HodgeVariation.PolarizedPeriodEnergy

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k


variable (π : E → MarkedPeriodMatrix k) (b : E)
    (S : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)
    (Y : (FamilyEnd k)ˣ)


theorem block_derivative (hπ : DifferentiableAt ℂ π b)
    (hy : (periodMatrixParts (π b)).2 = Y.val) (e : H) :
    DifferentiableAt ℝ (block π e) b := by
  let G := fun P : L × L => gradientBlock P.1 P.2 e.1 e.2
  have hg : DifferentiableAt ℝ G (periodMatrixParts (π b)) := by
    rw [show periodMatrixParts (π b) =
        ((periodMatrixParts (π b)).1,(ContinuousLinearEquiv.ofUnit Y).toContinuousLinearMap)
      from Prod.ext rfl hy]
    let p := ((periodMatrixParts (π b)).1,Y.val)
    have hx : DifferentiableAt ℝ (Prod.fst : L × L → L) p := differentiableAt_fst
    have hy' : DifferentiableAt ℝ (Prod.snd : L × L → L) p := differentiableAt_snd
    have hi : DifferentiableAt ℝ (fun a : L × L => Ring.inverse a.2) p := by
      have h : DifferentiableAt ℝ (Ring.inverse : L → L) (Prod.snd p) :=
        (hasFDerivAt_ringInverse (𝕜 := ℝ) Y).differentiableAt
      exact h.comp p hy'
    have hh := hi.clm_apply ((hx.clm_apply (differentiableAt_const e.1)).const_add e.2)
    exact ((hy'.clm_apply (differentiableAt_const e.1)).add (hx.clm_apply hh)).prodMk hh
  exact hg.comp b (periodMatrix_differential π b hπ).1.differentiableAt

def correction (u : E) (z : C) : C :=
  pulledSymplecticCorrection π b u (ContinuousLinearEquiv.ofUnit Y) z.1.2 z.2.2

theorem correction_eq (u : E) (z : C) :
    let X := (periodMatrixParts (π b)).1
    let v := correction π b Y u z
    let F := fderiv ℝ (block π (im z)) b
    J X Y (re v) = -swap (F (Complex.I • u)) ∧
    J X Y (im v) = -swap (F u) := by
  intro X v F
  let y := ContinuousLinearEquiv.ofUnit Y
  let solve := fun a : H => (y.symm (a.1 - X a.2), y a.2 - X (y.symm (a.1 - X a.2)))
  have hs (a : H) : fiberMetricBlock X y (solve a) = a := by
    simp [fiberMetricBlock,solve]
  have hr : fiberMetricBlock X (ContinuousLinearEquiv.ofUnit Y) (re v) =
      -(F (Complex.I • u)) := hs (-(F (Complex.I • u)))
  have hi : fiberMetricBlock X (ContinuousLinearEquiv.ofUnit Y) (im v) =
      -(F u) := hs (-(F u))
  rw [← map_neg swap, ← map_neg swap, ← hr, ← hi]
  exact ⟨rfl,rfl⟩

/-- Imaginary component of the vertical ∂̄ of the genuine Hodge energy. -/
def slope (z : C) (e : H) (s : E) := (antiPeriodDerivative (potential π S s) z e).im

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem slope_at (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hc : Compatible S (periodMatrixParts (π b)).1 Y) (z : C) (e : H) :
    slope π S z e b = S (swap (block π (im z) b)) e := by
  rw [slope,dbar_potential π b S Y hy hc,block_at π b Y hy]
  simp [hodge]

theorem slope_rate (hπ : DifferentiableAt ℂ π b) (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hn : polarizedNear π b S) (z : C) (e : H) (u : E) :
    fderiv ℝ (slope π S z e) b u = S (swap (fderiv ℝ (block π (im z)) b u)) e := by
  let T := (S.flip e).comp swap
  have eq : slope π S z e =ᶠ[𝓝 b] T ∘ block π (im z) := by
    filter_upwards [hn] with s hs
    obtain ⟨y,he,hc⟩ := hs
    exact slope_at π s S y he hc z e
  have hb := block_derivative π b Y hπ hy (im z)
  rw [(T.hasFDerivAt.comp b hb.hasFDerivAt |>.congr_of_eventuallyEq eq).fderiv]
  rfl

/-- Test the half d dᶜ of the energy against all vertical vectors.
The two mixed derivatives come from the two base directions u and iu. -/
def Orthogonal (z : C) (u : E) (v : C) : Prop :=
  ∀ w : C, fderiv ℝ (slope π S z (im w)) b (Complex.I • u) -
      fderiv ℝ (slope π S z (re w)) b u + verticalLevi π S b z v w = 0

theorem orthogonal_iff (hπ : DifferentiableAt ℂ π b) (hy : (periodMatrixParts (π b)).2 = Y.val)
    (hn : polarizedNear π b S) (z : C) (u : E) (v : C) :
    Orthogonal π b S z u v ↔ v = correction π b Y u z := by
  let X := (periodMatrixParts (π b)).1
  let g := hodge X Y S
  let c := correction π b Y u z
  have hc : Compatible S X Y := by
    obtain ⟨y,he,hc⟩ := hn.self_of_nhds
    rwa [show Y = y from Units.ext (hy.symm.trans he)]
  have e (w : C) : fderiv ℝ (slope π S z (im w)) b (Complex.I • u) -
      fderiv ℝ (slope π S z (re w)) b u + verticalLevi π S b z v w =
      g (re (v-c)) (im w) - g (im (v-c)) (re w) := by
    rw [slope_rate π b S Y hπ hy hn,slope_rate π b S Y hπ hy hn,
      vertical_levi_eq π b S Y hy hc]
    have cr := (correction_eq π b Y u z).1
    have ci := (correction_eq π b Y u z).2
    simp only [g,logMetric,re_B,im_B,hodge,ContinuousLinearMap.comp_apply,
      map_neg,neg_apply,map_sub,sub_apply,X,c,cr,ci]
    abel
  unfold Orthogonal
  simp only [e]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (join_parts (v-c)).symm.trans
    have hr : re (v-c) = 0 := by
      by_contra hr
      have he := h (join 0 (re (v-c)))
      simp only [im_join,re_join,map_zero,sub_zero] at he
      exact (hc.pos _ hr).ne' he
    have hi : im (v-c) = 0 := by
      by_contra hi
      have he := h (join (im (v-c)) 0)
      simp only [im_join,re_join,map_zero,zero_sub,neg_eq_zero] at he
      exact (hc.pos _ hi).ne' he
    rw [hr,hi]
    rfl
  · intro h w
    simp only [h, c, sub_self, map_zero, zero_apply]


end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
