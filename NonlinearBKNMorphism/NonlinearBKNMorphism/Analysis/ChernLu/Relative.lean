module
public import NonlinearBKNMorphism.Analysis.ChernLu.Chart
import all NonlinearBKNMorphism.Analysis.ChernLu.Bochner
public import NonlinearBKNMorphism.Analysis.Schwarz.Relative
import all NonlinearBKNMorphism.Analysis.Schwarz.Relative

public noncomputable section

open Filter Complex
open scoped Topology RealInnerProductSpace Manifold

namespace NonlinearBKNMorphism.ChernLu

variable {E V W T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Connection form on the target in a local unitary frame. -/
abbrev Coeff (T V : Type*) [NormedAddCommGroup T] [NormedSpace ℂ T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :=
  T → T →L[ℝ] V →L[ℝ] V

def pull (G : Coeff T V) (u : E → T) (v : E) (x : E) : V →L[ℝ] V :=
  G (u x) (fderiv ℝ u x v)

def curvature (G : Coeff T V) (y r s : T) (b : V) : V :=
  fderiv ℝ G y r s b - fderiv ℝ G y s r b + G y r (G y s b) - G y s (G y r b)

variable {u : E → T} {G : Coeff T V} {x : E}

private theorem pull_jet (hu : ContDiffAt ℝ 2 u x)
    (hG : DifferentiableAt ℝ G (u x)) (v : E) :
    HasFDerivAt (pull G u v)
      (G (u x) ∘L (fderiv ℝ (fderiv ℝ u) x).flip v +
        (fderiv ℝ G (u x) ∘L fderiv ℝ u x).flip (fderiv ℝ u x v)) x := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hG.hasFDerivAt.comp x (hu.differentiableAt (by norm_num)).hasFDerivAt).clm_apply
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  unfold pull
  simpa using h

/-- Pullback of the curvature from the target. The mixed second derivatives
of the map u cancel by symmetry of its second Fréchet differential. -/
theorem pull_curvature (hu : ContDiffAt ℝ 2 u x) (hG : DifferentiableAt ℝ G (u x))
    (v w : E) (b : V) :
    curv (pull G u v) (pull G u w) v w x b =
      curvature G (u x) (fderiv ℝ u x v) (fderiv ℝ u x w) b := by
  rw [curv, (pull_jet hu hG v).fderiv, (pull_jet hu hG w).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    pull, curvature, hu.isSymmSndFDerivAt (by simp) v w]
  abel

/-- Functoriality of curvature under constant coordinate projections. -/
theorem curvature_map (L : W →L[ℝ] V) {A B : E → W →L[ℝ] W}
    {C D : E → V →L[ℝ] V} (hA : DifferentiableAt ℝ A x)
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C x)
    (hD : DifferentiableAt ℝ D x)
    (ha : ∀ᶠ y in 𝓝 x, ∀ z, L (A y z) = C y (L z))
    (hb : ∀ᶠ y in 𝓝 x, ∀ z, L (B y z) = D y (L z)) (v w : E) (a : W) :
    L (curv A B v w x a) = curv C D v w x (L a) := by
  have aux {P : E → W →L[ℝ] W} {Q : E → V →L[ℝ] V}
      (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x)
      (hp : ∀ᶠ y in 𝓝 x, ∀ z, L (P y z) = Q y (L z)) (d : E) :
      L (fderiv ℝ P x d a) = fderiv ℝ Q x d (L a) := by
    have h := L.hasFDerivAt.comp x (hP.hasFDerivAt.clm_apply (hasFDerivAt_const a x))
    have h' := hQ.hasFDerivAt.clm_apply (hasFDerivAt_const (L a) x)
    have he : (L ∘ fun y => P y a) =ᶠ[𝓝 x] fun y => Q y (L a) := hp.mono fun _ h1 => h1 a
    have hh := h.unique (h'.congr_of_eventuallyEq he)
    simpa using congrArg (fun k : E →L[ℝ] V => k d) hh
  simp only [curv, map_add, map_sub, aux hA hC ha, aux hB hD hb,
    ha.self_of_nhds, hb.self_of_nhds]


variable {M ι : Type*} [Fintype ι] [TopologicalSpace M] [ChartedSpace E M]

abbrev Columns (ι V : Type*) := PiLp 2 (fun _ : ι => V)

/-- Each chart comes with its own frame. A,B are the cotangent connection
on the first tensor factor and C,D the pullback connection on the second.
The last two conditions record the action of the latter, column by column. -/
structure Frame (B : M → Module.Basis ι ℂ E) (v : M → ι → V) (p : M)
    (T : Type*) [NormedAddCommGroup T] [NormedSpace ℂ T] where
  u : E → T
  G : Coeff T V
  a : E → Columns ι V
  P : ι → E → Columns ι V →L[ℝ] Columns ι V
  Q : ι → E → Columns ι V →L[ℝ] Columns ι V
  C : ι → E → Columns ι V →L[ℝ] Columns ι V
  D : ι → E → Columns ι V →L[ℝ] Columns ι V
  hu : ContDiffAt ℝ 2 u (chartAt E p p)
  hG : DifferentiableAt ℝ G (u (chartAt E p p))
  columns : ∀ j, a (chartAt E p p) j = v p j
  localNorm : Schwarz.energy v ∘ (chartAt E p).symm =ᶠ[𝓝 (chartAt E p p)]
    fun x => ‖a x‖ ^ 2
  hP : ∀ i, DifferentiableAt ℝ (P i) (chartAt E p p)
  hQ : ∀ i, DifferentiableAt ℝ (Q i) (chartAt E p p)
  hC : ∀ i, DifferentiableAt ℝ (C i) (chartAt E p p)
  hD : ∀ i, DifferentiableAt ℝ (D i) (chartAt E p p)
  PD : ∀ i z, P i (chartAt E p p) (D i (chartAt E p p) z) =
    D i (chartAt E p p) (P i (chartAt E p p) z)
  QC : ∀ i z, Q i (chartAt E p p) (C i (chartAt E p p) z) =
    C i (chartAt E p p) (Q i (chartAt E p p) z)
  colX : ∀ i, ∀ᶠ y in 𝓝 (chartAt E p p), ∀ z j, (C i y z) j = pull G u (B p i) y (z j)
  colY : ∀ i, ∀ᶠ y in 𝓝 (chartAt E p p), ∀ z j, (D i y z) j = pull G u (I • B p i) y (z j)

namespace Frame

variable {B : M → Module.Basis ι ℂ E} {v : M → ι → V} {p : M}
    (s : Frame B v p T)

/-- The signed, contracted curvature pairing for one coordinate plane.
The complex bisectional curvature itself is –1/2 times this expression. -/
def signedPair (G : Coeff T V) (y r t : T) (b : V) : ℝ :=
  (inner ℂ ((-I) • curvature G y r t b) b).re

def grad : ℝ := ∑ i, ‖cov (s.P i + s.C i) (B p i) s.a (chartAt E p p)‖ ^ 2

theorem grad_nonneg : 0 ≤ s.grad := Finset.sum_nonneg fun _ _ => sq_nonneg _

def base : ℝ :=
  let x := chartAt E p p
  ∑ i, (inner ℂ ((-I) • curv (s.P i) (s.Q i) (B p i) (I • B p i) x (s.a x)) (s.a x)).re

def total : ℝ :=
  let x := chartAt E p p
  ∑ i, (inner ℂ ((-I) • curv (s.P i + s.C i) (s.Q i + s.D i)
    (B p i) (I • B p i) x (s.a x)) (s.a x)).re

def target : ℝ :=
  let x := chartAt E p p
  ∑ i, ∑ j, signedPair s.G (s.u x) (fderiv ℝ s.u x (B p i))
    (fderiv ℝ s.u x (I • B p i)) (v p j)

theorem column_curv (i j : ι) (z : Columns ι V) :
    (curv (s.C i) (s.D i) (B p i) (I • B p i) (chartAt E p p) z) j =
      curvature s.G (s.u (chartAt E p p)) (fderiv ℝ s.u (chartAt E p p) (B p i))
        (fderiv ℝ s.u (chartAt E p p) (I • B p i)) (z j) := by
  rw [← pull_curvature s.hu s.hG]
  exact curvature_map (PiLp.proj 2 (fun _ : ι => V) j) (s.hC i) (s.hD i)
    (pull_jet s.hu s.hG _).differentiableAt (pull_jet s.hu s.hG _).differentiableAt
    ((s.colX i).mono fun _ h z' => h z' j) ((s.colY i).mono fun _ h z' => h z' j)
    _ _ _

/-- Proposition 3.14, formula (FVu_expand), with target T the total space.
The arguments in the curvature of the vertical bundle are the actual
differentials of u. -/
theorem tensor_expansion : s.total = s.base + s.target := by
  unfold total base target
  dsimp only
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensor_curv (s.hP i) (s.hQ i) (s.hC i) (s.hD i) (s.PD i) (s.QC i), smul_add,
    inner_add_left, add_re]
  congr 1
  simp only [PiLp.inner_apply, re_sum, PiLp.smul_apply, column_curv, s.columns, signedPair]

def Holomorphic : Prop := HolomorphicAt B p s.a (s.P + s.C) (s.Q + s.D)

theorem relative_bochner (h : s.Holomorphic) :
    Schwarz.laplacian B (Schwarz.energy v) p = 2 * s.grad + s.base + s.target := by
  have hb := bochner h s.localNorm
  change Schwarz.laplacian B (Schwarz.energy v) p = 2 * s.grad + s.total at hb
  rw [hb, tensor_expansion, add_assoc]

/-- In flat product charts u=(id,φ) we use the map φ as u, since
the vertical connection is pulled back from the fibre alone. -/
def FlatChart (t : Frame B v p V) : Prop :=
  DifferentiableAt ℂ t.u (chartAt E p p) ∧
    ∀ i, fderiv ℂ t.u (chartAt E p p) (B p i) = v p i

def bisectional (t : Frame B v p V) (r b : V) : ℝ :=
  -(signedPair t.G (t.u (chartAt E p p)) r (I • r) b) / 2

theorem flat_target (t : Frame B v p V) (h : t.FlatChart) :
    t.target = -2 * ∑ i, ∑ j, t.bisectional (v p i) (v p j) := by
  unfold target bisectional
  simp only [h.1.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars',
    map_smul, h.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Lemma 3.16. This gives the precise Chern–Lu input of the Schwarz
estimates from local frames and first-order Cauchy–Riemann equations. -/
theorem chern_lu (t : ∀ p, Frame B v p V)
    (hh : ∀ p, (t p).Holomorphic) (hf : ∀ p, (t p).FlatChart) :
    Schwarz.ChernLu B v (fun p => (t p).grad) (fun p => (t p).base)
      (fun p => (t p).bisectional) := by
  intro p
  rw [relative_bochner _ (hh p), flat_target _ (hf p), neg_mul, sub_eq_add_neg]

theorem relative_schwarz [IsManifold 𝓘(ℝ,E) 2 M] (t : ∀ p, Frame B v p V)
    (hh : ∀ p, (t p).Holomorphic) (hf : ∀ p, (t p).FlatChart)
    (hM : CompactSpace M ∨ Schwarz.OmoriYau B)
    (he : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (Schwarz.energy v)) {μ κ : ℝ}
    (hm : 0 ≤ μ) (hb : ∀ p, -μ * Schwarz.energy v p ≤ (t p).base)
    (hk : 0 < κ) (hc : ∀ p r b, κ * ‖r‖ ^ 2 * ‖b‖ ^ 2 ≤ -2 * (t p).bisectional r b) :
    Schwarz.TraceAndForm v (κ⁻¹ * μ) ∧ (μ = 0 → ∀ p i, v p i = 0) :=
  Schwarz.relativeYauSchwarz B v hM he (chern_lu t hh hf)
    (fun p => (t p).grad_nonneg) hm hb hk hc

end Frame
end NonlinearBKNMorphism.ChernLu
