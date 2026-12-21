import NonlinearBKNMorphism.Geometry.HiggsBundles.EquivariantExterior
import NonlinearBKNMorphism.Geometry.HiggsBundles.CompatibleConnectionProjection
import NonlinearBKNMorphism.Geometry.HiggsBundles.VerticalBracketCurvatureSign

/-!
Li–Sheng, Definition 5.3 and the remarks on principal partial connections
and curvature correspondence. The principal partial form has domain the
pairs (u,v) whose projected vectors satisfy dπ(v) = i dπ(u).

The defining induction condition is global. A principal partial operator
is induced by some smooth principal connection on the entire bundle.
Existence is recorded as a proposition so the operator carries no choice
of representative. Its kernel is the compatible almost complex structure.
The curvature is computed intrinsically from the vertical graph bracket.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.CompatibleConnectionProjection
  (induced Compatible realization)
open NzLean.NonlinearHarmonicMetrics.AdjointCovariantVariationType
open NzLean.NonlinearHarmonicMetrics.VerticalBracketCurvatureSign
  (LocalSmooth01 part10 lieCAt curvature02 negativeVerticalBracket VerticalAt extendOne)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.HiggsBundles

open PrincipalForms

variable {B L T S H P : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace S] [ChartedSpace B S]
  [Group H] [TopologicalSpace H] [ChartedSpace L H]
  [TopologicalSpace P] [ChartedSpace T P]
  [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L]
  [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [IsManifold 𝓘(ℂ,B) ∞ S] [LieGroup 𝓘(ℂ,L) ∞ H]
  [IsManifold 𝓘(ℝ,T) ∞ P]

/-- A principal ∂̄-operator in the partial-form convention of the
remark on principal ∂̄-operators. Its graph identifies the vertical
vector belonging to each partial value. The last field expresses
precisely that the partial form is induced by a global principal
connection. In particular, local extensions alone do not suffice. -/
structure PrincipalDolbeault (π : PrincipalAtlas ℝ B L T S H P) where
  J : P → T →L[ℝ] T
  square : ∀ p u, J p (J p u) = -u
  base : ∀ p u, baseD π p (J p u) = Complex.I • baseD π p u
  vertical : ∀ p ξ, J p (orbit π p ξ) = orbit π p (Complex.I • ξ)
  invariant : ∀ g p u, J (π.act (p,g)) (translate π g p u) = translate π g p (J p u)
  smooth : ∀ p, LocalEnd J p
  value : ∀ (p : P) (u v : T),
    baseD π p v = Complex.I • baseD π p u → L
  identify : ∀ p u v h ξ, value p u v h = ξ ↔ v - J p u = orbit π p ξ
  inducedValue : ∃ A : PrincipalConnection π, ∀ p u v h,
    value p u v h = A.form p v - Complex.I • A.form p u

namespace PrincipalForms

/-- Real evaluation of the projection of a complex-valued two-form
onto type (0,2). Each argument contributes a factor of one half. -/
def project02 (J : P → T →L[ℝ] T) (β : P → T → T → L) (p : P) (u v : T) : L :=
  (4 : ℝ)⁻¹ • (β p u v - β p (J p u) (J p v) +
    Complex.I • (β p (J p u) v + β p u (J p v)))

lemma project02_tensor {J : P → T →L[ℝ] T} {β : P → T → T → L} {p : P}
    (hj : LocalEnd J p) (h : TensorAt β p) : TensorAt (project02 J β) p := by
  have hi := identity_end (T := T) p
  have k := (h.add (h.twist hj hj).neg).add
    (((h.twist hj hi).add (h.twist hi hj)).imag)
  have d := k.scale ((4 : ℝ)⁻¹)
  apply d.local_congr
  apply Eventually.of_forall
  intro q
  funext u v
  simp only [project02, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
    ContinuousLinearMap.id_apply, sub_eq_add_neg]

lemma project02_diag {J : P → T →L[ℝ] T} {β : P → T → T → L} {p : P}
    (h : TensorAt β p) (ha : ∀ u, β p u u = 0) (u : T) :
    project02 J β p u u = 0 := by
  unfold project02
  rw [ha, ha, h.skew ha (J p u) u, neg_add_cancel, smul_zero, sub_self,
    add_zero, smul_zero]

lemma project02_add (J : P → T →L[ℝ] T) (β γ : P → T → T → L)
    (p : P) (u v : T) :
    project02 J (β + γ) p u v = project02 J β p u v + project02 J γ p u v := by
  unfold project02
  rw [← smul_add ((4 : ℝ)⁻¹)]
  apply congrArg (fun z : L => (4 : ℝ)⁻¹ • z)
  simp only [Pi.add_apply, smul_add]
  abel

lemma bracket_i_left (x y : L) :
    groupBracket (H := H) (Complex.I • x) y =
      Complex.I • groupBracket (H := H) x y :=
  congrArg (fun a : L →L[ℂ] L => a y)
    (map_smul (groupBracket (L := L) (H := H)) Complex.I x)

lemma bracket_i_right (x y : L) :
    groupBracket (H := H) x (Complex.I • y) =
      Complex.I • groupBracket (H := H) x y :=
  map_smul (groupBracket (H := H) x) Complex.I y

lemma wedge_first {J : P → T →L[ℝ] T} {a θ : P → T →L[ℝ] L} {p : P}
    (ha : ∀ u, a p (J p u) = Complex.I • a p u)
    (ht : ∀ u, θ p (J p u) = Complex.I • θ p u) (u v : T) :
    bracketWedge (H := H) a θ p (J p u) v =
      Complex.I • bracketWedge (H := H) a θ p u v := by
  unfold bracketWedge
  rw [ha u, ht u, bracket_i_left, bracket_i_right, smul_sub]

lemma wedge_second {J : P → T →L[ℝ] T} {a θ : P → T →L[ℝ] L} {p : P}
    (ha : ∀ u, a p (J p u) = Complex.I • a p u)
    (ht : ∀ u, θ p (J p u) = Complex.I • θ p u) (u v : T) :
    bracketWedge (H := H) a θ p u (J p v) =
      Complex.I • bracketWedge (H := H) a θ p u v := by
  unfold bracketWedge
  rw [ha v, ht v, bracket_i_left, bracket_i_right, smul_sub]

lemma project02_wedge {J : P → T →L[ℝ] T} {a : P → T →L[ℝ] L} {p : P}
    (ha : ∀ u, a p (J p u) = Complex.I • a p u) (u v : T) :
    project02 J ((2 : ℝ)⁻¹ • bracketWedge (H := H) a a) p u v = 0 := by
  let β := (2 : ℝ)⁻¹ • bracketWedge (H := H) a a
  have he (s t : T) : β p (J p s) t = Complex.I • β p s t := by
    change (2 : ℝ)⁻¹ • bracketWedge (H := H) a a p (J p s) t =
      Complex.I • ((2 : ℝ)⁻¹ • bracketWedge (H := H) a a p s t)
    rw [wedge_first (H := H) (J := J) (a := a) (θ := a) (p := p) ha ha]
    exact (map_smul ((Complex.I • ContinuousLinearMap.id ℂ L).restrictScalars ℝ)
      ((2 : ℝ)⁻¹) (bracketWedge (H := H) a a p s t)).symm
  have hz : β p u v - β p (J p u) (J p v) +
      Complex.I • (β p (J p u) v + β p u (J p v)) = 0 := by
    rw [he u (J p v), he u v, smul_add Complex.I, smul_smul Complex.I,
      Complex.I_mul_I, neg_smul, one_smul]
    abel
  change project02 J β p u v = 0
  unfold project02
  rw [hz, smul_zero]

/-- The bracket of the imaginary components Ju and Jv in a moving frame. -/
def jTerm (j : T → T →L[ℝ] T) (x u v : T) : T :=
  fderiv ℝ j x (j x u) v - fderiv ℝ j x (j x v) u

/-- Real and imaginary components of the complexified bracket of the
fields u+iJu and v+iJv in local coordinates. -/
def graphBracket (j : T → T →L[ℝ] T) (x u v : T) : T × T :=
  (VectorField.lieBracket ℝ (fun _ : T => u) (fun _ : T => v) x -
    VectorField.lieBracket ℝ (fun z => j z u) (fun z => j z v) x,
   VectorField.lieBracket ℝ (fun _ : T => u) (fun z => j z v) x +
    VectorField.lieBracket ℝ (fun z => j z u) (fun _ : T => v) x)

lemma graphBracket_eq {j : T → T →L[ℝ] T} {x : T}
    (hj : ContDiffAt ℝ ∞ j x) (u v : T) :
    graphBracket j x u v = (-jTerm j x u v, altD j x u v) := by
  have d (w z : T) : fderiv ℝ (fun y => j y w) x z = fderiv ℝ j x z w :=
    congrArg (fun b : T →L[ℝ] T => b z)
      ((ContinuousLinearMap.apply ℝ T w).hasFDerivAt.comp x
        (hj.differentiableAt (by simp)).hasFDerivAt).fderiv
  have dc (w : T) : fderiv ℝ (fun _ : T => w) x = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) w x).fderiv
  simp only [graphBracket, VectorField.lieBracket, jTerm, altD, dc, d,
    ContinuousLinearMap.zero_apply, sub_eq_add_neg, neg_zero, zero_add, add_zero]

/-- Differentiation of a(Jv)=i a(v). The derivative of J supplies the
vertical-bracket term in the (0,2) projection. -/
lemma defect {a : T → T →L[ℝ] L} {j : T → T →L[ℝ] T} {x : T}
    (ha : ContDiffAt ℝ ∞ a x) (hj : ContDiffAt ℝ ∞ j x)
    (he : ∀ᶠ z in 𝓝 x, ∀ v, a z (j z v) = Complex.I • a z v) (u v : T) :
    a x (jTerm j x u v) - Complex.I • a x (altD j x u v) =
      altD a x u v - altD a x (j x u) (j x v) +
        Complex.I • (altD a x (j x u) v + altD a x u (j x v)) := by
  let R := (Complex.I • ContinuousLinearMap.id ℂ L).restrictScalars ℝ
  have da := (ha.differentiableAt (by simp)).hasFDerivAt
  have dj := (hj.differentiableAt (by simp)).hasFDerivAt
  have e (s t : T) : fderiv ℝ a x s (j x t) =
      Complex.I • fderiv ℝ a x s t - a x (fderiv ℝ j x s t) := by
    have hl := (ContinuousLinearMap.apply ℝ L t).hasFDerivAt.comp x (da.clm_comp dj)
    have hr := R.hasFDerivAt.comp x ((ContinuousLinearMap.apply ℝ L t).hasFDerivAt.comp x da)
    have h : (fun z => a z (j z t)) =ᶠ[𝓝 x] fun z => R (a z t) := by
      filter_upwards [he] with z hz
      exact hz t
    have eq := (hl.congr_of_eventuallyEq h.symm).unique hr
    have eh : a x (fderiv ℝ j x s t) + fderiv ℝ a x s (j x t) =
        Complex.I • fderiv ℝ a x s t := congrArg (fun D : T →L[ℝ] L => D s) eq
    rw [add_comm] at eh
    exact eq_sub_of_add_eq eh
  simp only [altD, jTerm, map_sub, e, smul_sub, smul_add, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul]
  abel

end PrincipalForms

namespace PrincipalDolbeault

variable {π : PrincipalAtlas ℝ B L T S H P} (D : PrincipalDolbeault π)

/-- The same global inducing connection supplies a smooth extension in
every chart. This is a consequence of the defining induction condition. -/
lemma smoothValue (p : P) : ∃ α : P → T →L[ℝ] L,
    ∀ᶠ q in 𝓝 p, Regular α q ∧ ∀ u v h,
      D.value q u v h = α q v - Complex.I • α q u := by
  obtain ⟨A,hA⟩ := D.inducedValue
  exact ⟨A.form, Eventually.of_forall fun q => ⟨connection_regular A q, hA q⟩⟩

lemma value_kernel (p : P) (u : T) : D.value p u (D.J p u) (D.base p u) = 0 := by
  apply (D.identify p u (D.J p u) (D.base p u) 0).mpr
  rw [sub_self, map_zero]

include D in
lemma vertical_representation (p : P) (u : T) (h : baseD π p u = 0) :
    ∃ ξ, orbit π p ξ = u := by
  have e : baseD π p u = Complex.I • baseD π p 0 := by rw [h, map_zero, smul_zero]
  let ξ := D.value p 0 u e
  have k := (D.identify p 0 u e ξ).mp rfl
  rw [map_zero, sub_zero] at k
  exact ⟨ξ,k.symm⟩

private lemma split_induced (A : PrincipalConnection π) (p : P) (u : T) :
    induced A p u = A.horizontal p (Complex.I • baseD π p u) +
      orbit π p (Complex.I • A.form p u) := by
  calc
    induced A p u = induced A p (A.horizontal p (baseD π p u) +
        orbit π p (A.form p u)) := congrArg (fun w => induced A p w) (A.decompose p u).symm
    _ = _ := ((realization π).1 A).1 p (baseD π p u) (A.form p u)

lemma connection_complex (A : PrincipalConnection π) (h : induced A = D.J)
    (p : P) (u : T) : A.form p (D.J p u) = Complex.I • A.form p u := by
  have kill (b : B) : A.form p (A.horizontal p b) = 0 := by
    have e := congrArg (A.form p) (A.decompose p (A.horizontal p b))
    rw [A.splits, map_add, A.reproduces] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  rw [← h, split_induced A p u, map_add, kill, zero_add]
  exact A.reproduces p _

/-- Agreement with the partial form is equivalent to agreement with its
kernel. The domain is precisely the domain in SamePartial. -/
theorem induces_iff (A : PrincipalConnection π) :
    induced A = D.J ↔ ∀ p u v h,
      D.value p u v h = A.form p v - Complex.I • A.form p u := by
  constructor
  · intro h p u v hv
    have e := congrArg (A.form p)
      ((D.identify p u v hv (D.value p u v hv)).mp rfl)
    rw [map_sub, D.connection_complex A h] at e
    exact (A.reproduces p _).symm.trans e.symm
  · intro h
    have ha (p : P) (u : T) : A.form p (D.J p u) = Complex.I • A.form p u := by
      apply sub_eq_zero.mp
      exact (h p u (D.J p u) (D.base p u)).symm.trans (D.value_kernel p u)
    funext p
    apply ContinuousLinearMap.ext
    intro u
    rw [split_induced A p u, ← D.base p u, ← ha p u]
    exact A.decompose p _

/-- Every principal partial operator has a global inducing connection.
This uses the defining equality on partial values and the graph
calculation in induces_iff. -/
theorem exists_inducing : ∃ A : PrincipalConnection π, induced A = D.J := by
  obtain ⟨A,hA⟩ := D.inducedValue
  exact ⟨A, (D.induces_iff A).mpr hA⟩

/-- The partial values and the induced almost complex structure determine
each other, independently of the representative connection. -/
theorem same_values_iff (E : PrincipalDolbeault π) :
    (∀ p u v h, D.value p u v h = E.value p u v h) ↔ D.J = E.J := by
  obtain ⟨A,hA⟩ := D.inducedValue
  have hJ := (D.induces_iff A).mpr hA
  constructor
  · intro hv
    apply hJ.symm.trans
    apply (E.induces_iff A).mpr
    intro p u v h
    exact (hv p u v h).symm.trans (hA p u v h)
  · intro he p u v h
    exact (hA p u v h).trans (((E.induces_iff A).mp (hJ.trans he) p u v h).symm)

lemma compatible_of_inducing (A : PrincipalConnection π) (h : induced A = D.J) :
    Compatible π D.J := by
  rw [← h]
  exact ((realization π).1 A).2

/-- Compatibility in the existing principal connection library follows
for every operator in the domain. -/
theorem compatible : Compatible π D.J := by
  obtain ⟨A,hA⟩ := D.exists_inducing
  exact D.compatible_of_inducing A hA

lemma agree_complex {α : P → T →L[ℝ] L} {p : P}
    (h : ∀ u v e, D.value p u v e = α p v - Complex.I • α p u) (u : T) :
    α p (D.J p u) = Complex.I • α p u :=
  sub_eq_zero.mp ((h u (D.J p u) (D.base p u)).symm.trans (D.value_kernel p u))

def inFrame (p : P) : T → T →L[ℝ] T := Classical.choose (D.smooth p)

lemma frame_spec (p : P) : ContDiffAt ℝ ∞ (D.inFrame p) (chartAt T p p) ∧
    ∀ᶠ z in 𝓝 (chartAt T p p), ∀ u,
      frame p z (D.inFrame p z u) = D.J ((chartAt T p).symm z) (frame p z u) :=
  Classical.choose_spec (D.smooth p)

lemma frame_value (p : P) : D.inFrame p (chartAt T p p) = D.J p := by
  apply ContinuousLinearMap.ext
  intro u
  have h := (D.frame_spec p).2.self_of_nhds u
  rw [frame_center, (chartAt T p).left_inv (mem_chart_source T p)] at h
  exact h

/-- Integrability of the complex base puts the bracket components in
the natural domain of the partial form. -/
lemma bracket_domain (p : P) (u v : T) :
    baseD π p (jTerm (D.inFrame p) (chartAt T p p) u v) =
      Complex.I • baseD π p (altD (D.inFrame p) (chartAt T p p) u v) := by
  let e := chartAt T p
  let x := e p
  let c := chartAt B (π.proj p)
  let f : T → B := fun z => c (π.proj (e.symm z))
  let j := D.inFrame p
  have hf : ContDiffAt ℝ ∞ f x := chart_smooth (projection_smooth π p)
  have df : fderiv ℝ f x = baseD π p := (chart_derivative (projection_smooth π p)).fderiv
  have hx : x ∈ e.target := e.map_source (mem_chart_source T p)
  have nh : ∀ᶠ z in 𝓝 x, π.proj (e.symm z) ∈ c.source := by
    have hp : ContinuousAt (fun z => π.proj (e.symm z)) x :=
      continuous_after (f := fun z : T => e.symm z) (g := π.proj) (x := x)
        (e.symm.continuousAt hx) (projection_smooth π (e.symm x)).continuousAt
    have hc : π.proj (e.symm x) ∈ c.source := by
      rw [show e.symm x = p from e.left_inv (mem_chart_source T p)]
      exact mem_chart_source B _
    exact hp.eventually (c.open_source.mem_nhds hc)
  have he : ∀ᶠ z in 𝓝 x, ∀ w,
      fderiv ℝ f z (j z w) = Complex.I • fderiv ℝ f z w := by
    filter_upwards [e.open_target.mem_nhds hx, nh, (D.frame_spec p).2] with z hz hy hj
    let q := e.symm z
    let b := tangentD ℂ B B c (π.proj q)
    have h₁ := tangent_has ((back_smooth ℝ (p := p) hz).mdifferentiableAt (by simp))
    have h₂ := tangent_has ((projection_smooth π q).mdifferentiableAt (by simp))
    have h₃ := real_derivative (forward_smooth ℂ (E := B) (p := π.proj p) hy)
    have hd (w : T) : fderiv ℝ f z w = b (baseD π q (frame p z w)) :=
      congrArg (fun M : T →L[ℝ] B => M w)
        (preferred (tangent_after (tangent_after h₁ h₂) h₃)).fderiv
    intro w
    rw [hd, hd, hj, D.base, map_smul]
  have h := defect (a := fderiv ℝ f) (j := j)
    (hf.fderiv_right (m := ∞) (by simp)) (D.frame_spec p).1 he u v
  have zero (s t : T) : altD (fderiv ℝ f) x s t = 0 :=
    sub_eq_zero.mpr (hf.isSymmSndFDerivAt (by simp) s t)
  simp only [zero, sub_zero, add_zero, smul_zero] at h
  rw [df] at h
  exact sub_eq_zero.mp h

/-- The partial curvature evaluated on two real tangent vectors. The
complexified graph bracket has components minus jTerm and altD. The two
(0,1) projections supply the factor one fourth. -/
def curvature (p : P) (u v : T) : L :=
  -((4 : ℝ)⁻¹ • D.value p (altD (D.inFrame p) (chartAt T p p) u v)
    (jTerm (D.inFrame p) (chartAt T p p) u v) (D.bracket_domain p u v))

/-- The vertical vector of the partial curvature is the (1,0) vertical
component of the actual complexified graph bracket. -/
theorem curvature_as_bracket (p : P) (u v : T) :
    orbit π p (D.curvature p u v) =
      (4 : ℝ)⁻¹ • ((graphBracket (D.inFrame p) (chartAt T p p) u v).1 +
        D.J p (graphBracket (D.inFrame p) (chartAt T p p) u v).2) := by
  let m := altD (D.inFrame p) (chartAt T p p) u v
  let n := jTerm (D.inFrame p) (chartAt T p p) u v
  have h : baseD π p n = Complex.I • baseD π p m := D.bracket_domain p u v
  have e := (D.identify p m n h (D.value p m n h)).mp rfl
  rw [graphBracket_eq (D.frame_spec p).1 u v]
  change orbit π p (-((4 : ℝ)⁻¹ • D.value p m n h)) =
    (4 : ℝ)⁻¹ • (-n + D.J p m)
  rw [map_neg, map_smul, ← e, ← smul_neg, neg_sub, sub_eq_add_neg, add_comm]

private lemma local_curvature {α : P → T →L[ℝ] L} {p : P}
    (h : ∀ᶠ q in 𝓝 p, Regular α q ∧ ∀ u v e,
      D.value q u v e = α q v - Complex.I • α q u) (u v : T) :
    -D.curvature p u v = project02 D.J (exteriorOne α) p u v := by
  let e := chartAt T p
  let x := e p
  let j := D.inFrame p
  let a := coeff α p
  have hx : x ∈ e.target := e.map_source (mem_chart_source T p)
  have hn : ∀ᶠ q in 𝓝 (e.symm x), Regular α q ∧ ∀ s t k,
      D.value q s t k = α q t - Complex.I • α q s := by
    rw [show e.symm x = p from e.left_inv (mem_chart_source T p)]
    exact h
  have hj : ∀ᶠ z in 𝓝 x, ∀ w, a z (j z w) = Complex.I • a z w := by
    filter_upwards [(D.frame_spec p).2, (e.symm.continuousAt hx).eventually hn]
      with z hz hq
    intro w
    change α (e.symm z) (frame p z (D.inFrame p z w)) =
      Complex.I • α (e.symm z) (frame p z w)
    rw [hz]
    exact D.agree_complex (α := α) (p := e.symm z) hq.2 _
  have ha := h.self_of_nhds.1
  have eq := defect (a := a) (j := j) (x := x) ha (D.frame_spec p).1 hj u v
  have ea : a x = α p := coeff_center α p
  have ej : j x = D.J p := D.frame_value p
  rw [ea, ej] at eq
  unfold curvature project02
  rw [neg_neg, h.self_of_nhds.2]
  simp only [exterior_calc ha]
  exact congrArg (fun y : L => (4 : ℝ)⁻¹ • y) eq

/-- Smooth extensions supplied by the inducing connection give smoothness
and alternation of the intrinsically defined partial curvature. -/
theorem curvature_form : IsTwoForm D.curvature := by
  intro p
  obtain ⟨α,h⟩ := D.smoothValue p
  have he := exterior_tensor (α := α) (p := p) (h.mono fun _ hq => hq.1)
  have hh := project02_tensor (D.smooth p) he
  have hn : ∀ᶠ q in 𝓝 p, D.curvature q = (-project02 D.J (exteriorOne α)) q := by
    filter_upwards [eventually_eventually_nhds.mpr h] with q hq
    funext u v
    have e := congrArg (fun y : L => -y) (D.local_curvature (α := α) (p := q) hq u v)
    rw [neg_neg] at e
    exact e
  refine ⟨hh.neg.local_congr hn, ?_⟩
  intro u
  have k := D.local_curvature h u u
  rw [project02_diag he (exterior_diag α p)] at k
  exact neg_eq_zero.mp k

/-- The sign convention of Definition 5.3, with the full principal
curvature dA+[A,A]/2 projected onto its (0,2) component. -/
theorem curvature_of_inducing (A : PrincipalConnection π) (h : induced A = D.J)
    (p : P) (u v : T) :
    -D.curvature p u v = project02 D.J
      (exteriorOne A.form + (2 : ℝ)⁻¹ • bracketWedge (H := H) A.form A.form) p u v := by
  have ha : ∀ᶠ q in 𝓝 p, Regular A.form q ∧ ∀ s t e,
      D.value q s t e = A.form q t - Complex.I • A.form q s :=
    Eventually.of_forall fun q => ⟨connection_regular A q, (D.induces_iff A).mp h q⟩
  rw [project02_add, project02_wedge (H := H) (J := D.J) (a := A.form)
    (p := p) (D.connection_complex A h p), add_zero]
  exact D.local_curvature ha u v

/-- The project's complexified field evaluation has the same negative
vertical-bracket sign for the compatible structure of the operator. -/
theorem curvature_on_fields (A : PrincipalConnection π) (h : induced A = D.J)
    (p : P) (U V : P → T × T) (hu : LocalSmooth01 A p U) (hv : LocalSmooth01 A p V) :
    let r := part10 (D.J p) (lieCAt p U V)
    VerticalAt π p r ∧ curvature02 A p (U p) (V p) = -extendOne (A.form p) r := by
  have k := negativeVerticalBracket π A p U V hu hv
  rw [h] at k
  exact k

end PrincipalDolbeault

end ComplexFiberBundle.Geometry.HiggsBundles

end