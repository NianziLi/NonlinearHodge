import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Harmonicity under a totally geodesic map of targets

In local coordinates the target Christoffel symbols and the domain metric
contraction are the inputs of the tension field. The differential
identity for an affine map of connections is the totally geodesic input.
-/

noncomputable section
open scoped BigOperators

namespace NonlinearHodge.PaperGeometry.HarmonicReduction

variable {B Y Z : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The covariant Hessian in local coordinates. All Christoffel
coefficients are evaluated at the given domain and image points. -/
def covariantHessian (ΓB : B → B → B) (ΓY : Y → Y → Y)
    (h : B → Y) (b u v : B) : Y :=
  let dh := fderiv ℝ h b
  fderiv ℝ (fderiv ℝ h) b u v + ΓY (dh u) (dh v) - dh (ΓB u v)

/-- The local tension uses the inverse-metric coefficients in any frame. -/
def tension {ι : Type*} [Fintype ι] (frame : ι → B) (g : ι → ι → ℝ)
    (ΓB : B → B → B) (ΓY : Y → Y → Y) (h : B → Y) (b : B) : Y :=
  ∑ i, ∑ j, g i j • covariantHessian ΓB ΓY h b (frame i) (frame j)

/-- The covariant Hessian depends only on the germ of its map. -/
theorem covariantHessian_congr (ΓB : B → B → B) (ΓY : Y → Y → Y)
    {h k : B → Y} {b : B} (e : h =ᶠ[nhds b] k) (u v : B) :
    covariantHessian ΓB ΓY h b u v = covariantHessian ΓB ΓY k b u v := by
  simp only [covariantHessian,e.fderiv_eq,e.fderiv.fderiv_eq]

theorem tension_congr {ι : Type*} [Fintype ι] (frame : ι → B) (m : ι → ι → ℝ)
    (ΓB : B → B → B) (ΓY : Y → Y → Y) {h k : B → Y} {b : B} (e : h =ᶠ[nhds b] k) :
    tension frame m ΓB ΓY h b = tension frame m ΓB ΓY k b := by
  simp only [tension,covariantHessian_congr ΓB ΓY e]

/-- The covariant Hessian chain rule, keeping the contribution from
the covariant Hessian of the outer map. -/
theorem covariantHessian_comp_add
    (ΓB : B → B → B) (ΓY : Y → Y → Y) (ΓZ : Z → Z → Z)
    (h : B → Y) (g : Y → Z) (b u v : B)
    (hh : ContDiffAt ℝ 2 h b) (hg : ContDiffAt ℝ 2 g (h b)) :
    covariantHessian ΓB ΓZ (g ∘ h) b u v =
      fderiv ℝ g (h b) (covariantHessian ΓB ΓY h b u v) +
        covariantHessian ΓY ΓZ g (h b) (fderiv ℝ h b u) (fderiv ℝ h b v) := by
  let dh := fderiv ℝ h
  let dg := fderiv ℝ g
  have dh₀ := hh.differentiableAt (by norm_num)
  have dg₀ := hg.differentiableAt (by norm_num)
  have dh₁ : DifferentiableAt ℝ dh b :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have dg₁ : DifferentiableAt ℝ dg (h b) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have germ : (fun y => fderiv ℝ (g ∘ h) y v) =ᶠ[nhds b] fun y => dg (h y) (dh y v) := by
    have nearh := hh.eventually (by simp)
    have nearg : ∀ᶠ y in nhds b, ContDiffAt ℝ 2 g (h y) :=
      dh₀.continuousAt.tendsto.eventually (hg.eventually (by simp))
    filter_upwards [nearh,nearg] with y hy ht
    exact congrArg (fun d : B →L[ℝ] Z => d v)
      (fderiv_comp y (ht.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num)))
  let ev : (B →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y v
  have d₁ := (dg₁.hasFDerivAt.comp b dh₀.hasFDerivAt).clm_apply
    (ev.hasFDerivAt.comp b dh₁.hasFDerivAt)
  have e₁ := congrArg (fun d : B →L[ℝ] Z => d u) (germ.fderiv_eq.trans d₁.fderiv)
  have e₂ : fderiv ℝ (fun y => fderiv ℝ (g ∘ h) y v) b u =
      fderiv ℝ (fderiv ℝ (g ∘ h)) b u v := by
    let ev' : (B →L[ℝ] Z) →L[ℝ] Z := ContinuousLinearMap.apply ℝ Z v
    have hm : DifferentiableAt ℝ (fderiv ℝ (g ∘ h)) b :=
      ((hg.comp b hh).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact congrArg (fun d : B →L[ℝ] Z => d u) (ev'.hasFDerivAt.comp b hm.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ (g ∘ h) y v) b u =
    dg (h b) (fderiv ℝ dh b u v) + fderiv ℝ dg (h b) (dh b u) (dh b v) at e₁
  rw [e₂] at e₁
  simp only [covariantHessian, fderiv_comp b dg₀ dh₀, e₁]
  change dg (h b) (fderiv ℝ dh b u v) + fderiv ℝ dg (h b) (dh b u) (dh b v) +
    ΓZ (dg (h b) (dh b u)) (dg (h b) (dh b v)) - dg (h b) (dh b (ΓB u v)) =
      dg (h b) (fderiv ℝ dh b u v + ΓY (dh b u) (dh b v) - dh b (ΓB u v)) +
        (fderiv ℝ dg (h b) (dh b u) (dh b v) +
          ΓZ (dg (h b) (dh b u)) (dg (h b) (dh b v)) - dg (h b) (ΓY (dh b u) (dh b v)))
  rw [map_sub,map_add]
  abel

/-- The covariant Hessian commutes with a target map that preserves the
given connections. -/
theorem covariantHessian_comp
    (ΓB : B → B → B) (ΓY : Y → Y → Y) (ΓZ : Z → Z → Z)
    (h : B → Y) (g : Y → Z) (b u v : B)
    (hh : ContDiffAt ℝ 2 h b) (hg : ContDiffAt ℝ 2 g (h b))
    (affine : ∀ x y : Y,
      fderiv ℝ (fderiv ℝ g) (h b) x y +
        ΓZ (fderiv ℝ g (h b) x) (fderiv ℝ g (h b) y) =
        fderiv ℝ g (h b) (ΓY x y)) :
    covariantHessian ΓB ΓZ (g ∘ h) b u v =
      fderiv ℝ g (h b) (covariantHessian ΓB ΓY h b u v) := by
  rw [covariantHessian_comp_add ΓB ΓY ΓZ h g b u v hh hg]
  simp only [covariantHessian,affine,sub_self,add_zero]

/-- In a chart, a parametrized geodesic has zero covariant
acceleration. The connection coefficient is evaluated at its value
at the given parameter. -/
def GeodesicAt (ΓY : Y → Y → Y) (γ : ℝ → Y) (t : ℝ) : Prop :=
  covariantHessian (fun _ _ => 0) ΓY γ t 1 1 = 0

/-- Geodesic acceleration is determined by the germ of the curve. -/
theorem GeodesicAt.congr {ΓY : Y → Y → Y} {γ δ : ℝ → Y} {t : ℝ}
    (h : GeodesicAt ΓY γ t) (e : δ =ᶠ[nhds t] γ) : GeodesicAt ΓY δ t := by
  exact (covariantHessian_congr (fun _ _ : ℝ => 0) ΓY e 1 1).trans h

/-- Preservation of parametrized geodesics with arbitrary initial
velocity implies the affine identity for torsion-free connections. -/
theorem affine_of_geodesics (ΓY : Y →L[ℝ] Y →L[ℝ] Y) (ΓZ : Z →L[ℝ] Z →L[ℝ] Z)
    (symY : ∀ u v, ΓY u v = ΓY v u) (symZ : ∀ u v, ΓZ u v = ΓZ v u)
    (g : Y → Z) (y : Y) (hg : ContDiffAt ℝ 2 g y)
    (curves : ∀ v : Y, ∃ γ : ℝ → Y, γ 0 = y ∧ fderiv ℝ γ 0 1 = v ∧ ContDiffAt ℝ 2 γ 0 ∧
      GeodesicAt (fun u v => ΓY u v) γ 0 ∧ GeodesicAt (fun u v => ΓZ u v) (g ∘ γ) 0)
    (u v : Y) :
    fderiv ℝ (fderiv ℝ g) y u v + ΓZ (fderiv ℝ g y u) (fderiv ℝ g y v) =
      fderiv ℝ g y (ΓY u v) := by
  let D := fderiv ℝ g y
  let D₂ := fderiv ℝ (fderiv ℝ g) y
  let A (u v : Y) := D₂ u v + ΓZ (D u) (D v) - D (ΓY u v)
  have diag (v : Y) : A v v = 0 := by
    obtain ⟨γ,hy,hv,hγ,source,target⟩ := curves v
    have smooth : ContDiffAt ℝ 2 g (γ 0) := hy.symm ▸ hg
    have chain := covariantHessian_comp_add (fun _ _ : ℝ => 0)
      (fun u v => ΓY u v) (fun u v => ΓZ u v) γ g 0 1 1 hγ smooth
    rw [show covariantHessian (fun _ _ : ℝ => 0) (fun u v => ΓZ u v) (g ∘ γ) 0 1 1 = 0 from target,
      show covariantHessian (fun _ _ : ℝ => 0) (fun u v => ΓY u v) γ 0 1 1 = 0 from source,
      hy, hv, map_zero, zero_add] at chain
    exact chain.symm
  have sym (u v : Y) : A u v = A v u := by
    dsimp only [A,D,D₂]
    rw [(hg.isSymmSndFDerivAt (by norm_num)).eq u v, symY u v, symZ]
  have addLeft (a b c : Y) : A (a + b) c = A a c + A b c := by
    dsimp only [A]
    simp only [map_add, ContinuousLinearMap.add_apply]
    abel
  have addRight (a b c : Y) : A a (b + c) = A a b + A a c := by
    dsimp only [A]
    simp only [map_add]
    abel
  have h := diag (u + v)
  rw [addLeft, addRight, addRight, diag u, diag v, zero_add, add_zero, sym v u] at h
  have hzero : A u v = 0 := by
    rwa [← two_smul ℝ, smul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact sub_eq_zero.mp hzero

/-- A totally geodesic equivariant pushout of a harmonic reduction has
zero tension. The choice of the local domain frame and metric is shared
by the two target maps. -/
theorem tension_comp {ι : Type*} [Fintype ι] (frame : ι → B) (m : ι → ι → ℝ)
    (ΓB : B → B → B) (ΓY : Y → Y → Y) (ΓZ : Z → Z → Z)
    (h : B → Y) (g : Y → Z) (b : B)
    (hh : ContDiffAt ℝ 2 h b) (hg : ContDiffAt ℝ 2 g (h b))
    (affine : ∀ x y : Y,
      fderiv ℝ (fderiv ℝ g) (h b) x y +
        ΓZ (fderiv ℝ g (h b) x) (fderiv ℝ g (h b) y) =
        fderiv ℝ g (h b) (ΓY x y))
    (harmonic : tension frame m ΓB ΓY h b = 0) :
    tension frame m ΓB ΓZ (g ∘ h) b = 0 := by
  rw [← map_zero (fderiv ℝ g (h b)),← harmonic]
  unfold tension
  simp only [map_sum,map_smul,covariantHessian_comp ΓB ΓY ΓZ h g b _ _ hh hg affine]

/-- In a Hermitian frame, the real trace pairs each vector with its
complex rotation. Vanishing of the `(1,1)` part of the covariant Hessian
implies zero tension for any such frame and for all Hermitian diagonal
inverse-metric coefficients. -/
theorem tension_eq_zero_of_pluriharmonic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (frame : ι → B) (J : B → B) (weight : ι → ℝ)
    (ΓB : B → B → B) (ΓY : Y → Y → Y) (h : B → Y) (b : B)
    (pluriharmonic : ∀ u : B, covariantHessian ΓB ΓY h b u u +
      covariantHessian ΓB ΓY h b (J u) (J u) = 0) :
    tension (fun i : ι × Fin 2 => if i.2 = 0 then frame i.1 else J (frame i.1))
      (fun i j => if j = i then weight i.1 else 0) ΓB ΓY h b = 0 := by
  unfold tension
  simp only [ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [if_pos rfl,h10,if_true,if_false]
  rw [← smul_add,pluriharmonic,smul_zero]

end NonlinearHodge.PaperGeometry.HarmonicReduction
