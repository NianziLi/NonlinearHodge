import NonlinearBKNMorphism.Geometry.Linearization.SecondDerivative

/-!
# The relative tangent frame and its Dolbeault derivative

In the adapted coordinates of `lem:F_subbundle`, u is the *fiber* component
of the immersion. The base component is a complex linear projection p.
The coefficient Γ is contracted against one fixed antiholomorphic coordinate
vector. No holomorphicity of Γ in the fiber is needed.
-/

open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearBKNMorphism.Linearization
open Filter Topology

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations

universe u
variable {A B V : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {p : A →L[ℂ] B} {Γ : B × V → V} {u : A → V} {x : A}

/-- Coefficient of the pulled-back Dolbeault derivative in the relative
frame, with the negative sign from the horizontal bracket. -/
def verticalDbar (p : A →L[ℂ] B) (Γ : B × V → V) (u S : A → V) (x w : A) :=
  delta false S x w - delta true (fun z => Γ (p x, z)) (u x) (S x)

omit [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ ℂ A] in
/-- The real derivative along a vertical vector equals its (1,0) part. -/
theorem vertical_differential {v : A}
    (hI : fderiv ℝ u x (Complex.I • v) = Complex.I • fderiv ℝ u x v) :
    delta true u x v = fderiv ℝ u x v := by
  change (2 : ℂ)⁻¹ • (fderiv ℝ u x v - Complex.I • fderiv ℝ u x (Complex.I • v)) = _
  rw [hI, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

omit [IsScalarTower ℝ ℂ V] in
/-- Differentiate a pulled-back coefficient in a vertical direction.
The antiholomorphic derivative of Γ need not vanish. -/
theorem vertical_chain (hu : DifferentiableAt ℝ u x)
    (hg : DifferentiableAt ℝ Γ (p x,u x))
    {v : A} (hv : p v = 0)
    (hI : fderiv ℝ u x (Complex.I • v) = Complex.I • fderiv ℝ u x v) :
    delta true (fun y => Γ (p y, u y)) x v =
      delta true (fun z => Γ (p x,z)) (u x) (delta true u x v) := by
  have dp := (p.restrictScalars ℝ).hasFDerivAt (x := x)
  have d1 := hg.hasFDerivAt.comp x (dp.prodMk hu.hasFDerivAt)
  have d2 := hg.hasFDerivAt.comp (u x) ((hasFDerivAt_const (𝕜 := ℝ) (p x) (u x)).prodMk
    (hasFDerivAt_id (u x)))
  have e1 (w : A) : fderiv ℝ (fun y => Γ (p y, u y)) x w =
      fderiv ℝ Γ (p x,u x) (p w, fderiv ℝ u x w) := DFunLike.congr_fun d1.fderiv w
  have e2 (a : V) : fderiv ℝ (fun z => Γ (p x,z)) (u x) a =
      fderiv ℝ Γ (p x,u x) (0,a) := DFunLike.congr_fun d2.fderiv a
  rw [vertical_differential hI]
  unfold delta
  rw [e1, e1, e2, e2, hv, map_smul, hv, smul_zero, hI]

/-- In the relative tangent frame Vₐ = ∂ₐu one has ∂̄_E Vₐ = 0.
Only the germ of the pseudo-holomorphicity equation is used. -/
theorem relativeFrame_dbar (hu : ContDiffAt ℝ 2 u x)
    (hg : DifferentiableAt ℝ Γ (p x,u x))
    {v : A} (hv : p v = 0)
    (hI : fderiv ℝ u x (Complex.I • v) = Complex.I • fderiv ℝ u x v)
    {w : A} (hp : ∀ᶠ y in 𝓝 x, delta false u y w = Γ (p y, u y)) :
    verticalDbar p Γ u (fun y => delta true u y v) x w = 0 := by
  have he : (fun y => delta false u y w) =ᶠ[𝓝 x] (fun y => Γ (p y, u y)) := hp
  rw [verticalDbar, delta_commute hu, ← vertical_chain (hu.differentiableAt two_ne_zero) hg hv hI]
  unfold delta at he ⊢
  rw [he.fderiv_eq, sub_self]

section Classical

variable {c : B → A →L[ℂ] V} {y : B}

omit [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] in
/-- Differential of the frame map applied to a moving vector. We
differentiate over ℝ without assuming that the frame is holomorphic. -/
private theorem frame_apply {g : B → A} (hc : DifferentiableAt ℝ c y)
    (hg : DifferentiableAt ℝ g y) (v : B) :
    fderiv ℝ (fun s => c s (g s)) y v =
      c y (fderiv ℝ g y v) + fderiv ℝ c y v (g y) := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ A V ℝ ℝ
  have h := (R.hasFDerivAt.comp y hc.hasFDerivAt).clm_apply hg.hasFDerivAt
  exact DFunLike.congr_fun h.fderiv v

omit [IsScalarTower ℝ ℂ B] in
/-- Wirtinger derivative of the frame map applied to a moving vector. -/
theorem delta_frame_apply {g : B → A} (hc : DifferentiableAt ℝ c y)
    (hg : DifferentiableAt ℝ g y) (v : B) (q : Bool) :
    delta q (fun s => c s (g s)) y v =
      c y (delta q g y v) + delta q c y v (g y) := by
  unfold delta
  rw [frame_apply hc hg,frame_apply hc hg,splitC_add]
  have h := splitC_map (c y).toLinearMap q (fderiv ℝ g y v) (fderiv ℝ g y (Complex.I • v))
  change splitC q (c y _) (c y _) = c y (splitC q _ _) at h
  rw [h]
  cases q <;> rfl

def inclusionChart (c : B → A →L[ℂ] V) (p : B × A) := c p.1 p.2

omit [IsScalarTower ℝ ℂ B] in
/-- In the total space the (0,1) derivative along the fiber variable
vanishes. The remaining term is exactly (∂̄ c)y. -/
theorem inclusion_dbar (hc : DifferentiableAt ℝ c y) (w : A) (v : B) (a : A) :
    delta false (inclusionChart c) (y,w) (v,a) = delta false c y v w := by
  have hp : DifferentiableAt ℝ (fun p : B × A => c p.1) (y,w) :=
    hc.comp (y,w) differentiableAt_fst
  have df : HasFDerivAt (@Prod.fst B A) (ContinuousLinearMap.fst ℝ B A) (y,w) := hasFDerivAt_fst
  have he (q : B × A) : fderiv ℝ (fun p : B × A => c p.1) (y,w) q =
      fderiv ℝ c y q.1 :=
    DFunLike.congr_fun (hc.hasFDerivAt.comp (y,w) df).fderiv q
  unfold inclusionChart
  rw [delta_frame_apply hp differentiableAt_snd]
  have hz : delta false (@Prod.snd B A) (y,w) (v,a) = 0 := by
    unfold delta
    rw [hasFDerivAt_snd.fderiv]
    change (2 : ℂ)⁻¹ • (a + Complex.I • (Complex.I • a)) = 0
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]
  rw [hz, map_zero, zero_add]
  unfold delta
  rw [he,he]
  rfl

omit [IsScalarTower ℝ ℂ B] in
/-- Example `ex:higgs_subbundle` in the adapted chart.
On the left the two types of the Higgs derivative are taken modulo the
relative tangent space. On the right both operators preserve the
subbundle for *every* smooth local coefficient vector. -/
theorem higgs_subbundle_iff (hc : DifferentiableAt ℝ c y) (θ : B → V →ₗ[ℂ] V) :
    let F := (c y).toLinearMap.range
    (∀ (v : B) (a w : A),
      F.mkQ (delta false (inclusionChart c) (y,w) (v,a)) = 0 ∧
      F.mkQ (-(θ v) (inclusionChart c (y,w))) = 0) ↔
    (∀ (v : B) (g : B → A), DifferentiableAt ℝ g y →
      delta false (fun s => c s (g s)) y v ∈ F ∧ θ v (c y (g y)) ∈ F) := by
  intro F
  constructor
  · intro h v g hg
    obtain ⟨ha,hb⟩ := h v 0 (g y)
    rw [inclusion_dbar hc] at ha
    rw [delta_frame_apply hc hg]
    exact ⟨F.add_mem ⟨_, rfl⟩ ((Submodule.Quotient.mk_eq_zero _).1 ha),
      F.neg_mem_iff.mp ((Submodule.Quotient.mk_eq_zero _).1 hb)⟩
  · intro h v a w
    obtain ⟨ha,hb⟩ := h v (fun _ => w) (differentiableAt_const _)
    rw [inclusion_dbar hc]
    rw [delta_frame_apply hc (differentiableAt_const _), delta_const, map_zero, zero_add] at ha
    exact ⟨(Submodule.Quotient.mk_eq_zero _).2 ha, (Submodule.Quotient.mk_eq_zero _).2
      (F.neg_mem hb)⟩

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℂ B] in
/-- The full real derivative remembers the vertical contribution. -/
theorem inclusion_derivative (hc : DifferentiableAt ℝ c y) (w : A) (v : B) (a : A) :
    fderiv ℝ (inclusionChart c) (y,w) (v,a) = c y a + fderiv ℝ c y v w := by
  have df : HasFDerivAt (@Prod.fst B A) (ContinuousLinearMap.fst ℝ B A) (y,w) := hasFDerivAt_fst
  have ds : HasFDerivAt (@Prod.snd B A) (ContinuousLinearMap.snd ℝ B A) (y,w) := hasFDerivAt_snd
  have d := hc.hasFDerivAt.comp (y,w) df
  have h := frame_apply d.differentiableAt ds.differentiableAt (v,a)
  rw [ds.fderiv,d.fderiv] at h
  exact h

omit [IsScalarTower ℝ ℂ B] [NormedSpace ℂ B] in
/-- Flat analogue of the Higgs subbundle criterion. The induced real
horizontal lift has vertical coefficient -A(v) at a vector in the fiber. -/
theorem flat_subbundle_iff (hc : DifferentiableAt ℝ c y) (D : B → V →ₗ[ℂ] V) :
    let F := (c y).toLinearMap.range
    (∀ (v : B) (a w : A),
      F.mkQ (fderiv ℝ (inclusionChart c) (y,w) (v,a) + D v (inclusionChart c (y,w))) = 0) ↔
    (∀ (v : B) (g : B → A), DifferentiableAt ℝ g y →
      fderiv ℝ (fun s => c s (g s)) y v + D v (c y (g y)) ∈ F) := by
  intro F
  constructor
  · intro h v g hg
    have ha := h v (fderiv ℝ g y v) (g y)
    rw [inclusion_derivative hc] at ha
    rw [frame_apply hc hg]
    exact (Submodule.Quotient.mk_eq_zero _).1 ha
  · intro h v a w
    have ha := h v (fun _ => w) (differentiableAt_const _)
    rw [frame_apply hc (differentiableAt_const _), fderiv_const_apply, zero_apply, map_zero,
      zero_add] at ha
    rw [inclusion_derivative hc, add_assoc]
    exact (Submodule.Quotient.mk_eq_zero _).2 (F.add_mem ⟨a,rfl⟩ ha)

end Classical

end NonlinearBKNMorphism.Subfibrations
