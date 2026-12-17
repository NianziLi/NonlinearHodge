import ComplexFiberBundle.Geometry.Hitchin.TraceCoordinates.HitchinMatrixRelator
import ComplexFiberBundle.Geometry.GaugeTheory.HitchinStabilizerTransport
import Mathlib.Analysis.Calculus.Implicit

/-! # Regular level charts for the surface representation equations -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]

/-- The identity chart of a represented group, extended to the ambient
matrix space near the identity, with its derivative on the Lie algebra. -/
structure MatrixGroupIdentityChart (H : Subgroup Aˣ) (L : Submodule ℝ A) where
  coordinate : A → L
  smooth : ContDiffAt ℝ ∞ coordinate 1
  atOne : coordinate 1 = 0
  tangent : ∀ v : L, fderiv ℝ coordinate 1 v.val = v
  detectsIdentity : ∀ᶠ x : A in 𝓝 1, ∀ g : H, (g.val : A) = x →
    (coordinate x = 0 ↔ x = 1)

/-- The right-trivialized derivative on the Lie algebra of the represented group. -/
def surfaceRelationCLM {g : ℕ} (H : Subgroup Aˣ) (L : Submodule ℝ A)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) (ρ : Weil.SurfaceGroup g →* H) :
    (Fin g × Bool → L) →L[ℝ] L :=
  (relatorDerivative (matrixAdjointOn H L inv) (fun j => ρ (PresentedGroup.of j))
    (List.finRange g)).toContinuousLinearMap

/-- The represented group relation in the chosen target coordinates. -/
def surfaceRelationInChart {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (chart : MatrixGroupIdentityChart H L) (ρ : Weil.SurfaceGroup g →* H) :
    (Fin g × Bool → L) → L :=
  chart.coordinate ∘ exponentialRelator L (fun j => (ρ (PresentedGroup.of j)).val) (List.finRange g)

theorem hasStrictFDerivAt_surfaceRelationInChart {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (chart : MatrixGroupIdentityChart H L)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) (ρ : Weil.SurfaceGroup g →* H) :
    HasStrictFDerivAt (surfaceRelationInChart chart ρ) (surfaceRelationCLM H L inv ρ) 0 := by
  let u := fun j => (ρ (PresentedGroup.of j)).val
  let word := exponentialRelator L u (List.finRange g)
  have rel : Weil.handleWord u (List.finRange g) = 1 :=
    Weil.representation_relation (H.subtype.comp ρ)
  have atZero : word 0 = 1 := by
    change (↑(Weil.handleWord (exponentialGenerators L u 0) (List.finRange g) : Aˣ) : A) = 1
    rw [exponentialGenerators_zero, rel, Units.val_one]
  have dw := contDiffAt_exponentialRelator L u (List.finRange g) 0
  have smooth := (show ContDiffAt ℝ ∞ chart.coordinate (word 0) from atZero.symm ▸ chart.smooth).comp 0 dw
  have dc : HasFDerivAt chart.coordinate (fderiv ℝ chart.coordinate 1) (word 0) := by
    rw [atZero]
    exact (chart.smooth.differentiableAt (by simp)).hasFDerivAt
  have derivative := dc.comp 0 (dw.differentiableAt (by simp)).hasFDerivAt
  have eq : fderiv ℝ (chart.coordinate ∘ word) 0 = surfaceRelationCLM H L inv ρ := by
    apply ContinuousLinearMap.ext
    intro v
    have eval := DFunLike.congr_fun derivative.fderiv v
    rw [eval]
    change (fderiv ℝ chart.coordinate 1) (fderiv ℝ word 0 v) =
      relatorDerivative (matrixAdjointOn H L inv) (fun j => ρ (PresentedGroup.of j))
        (List.finRange g) v
    rw [fderiv_exponentialRelator_apply, rel, Units.val_one, mul_one,
      ← relatorDerivative_matrixAdjointOn_val H L inv _ _ v]
    exact chart.tangent _
  have h := smooth.hasStrictFDerivAt_fderiv (by simp)
  rwa [eq] at h

omit [FiniteDimensional ℝ A] in
/-- Near the base representation, the coordinate equation cuts out
the actual relation, as a consequence of the identity chart. -/
theorem surfaceRelationInChart_zero_iff {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (chart : MatrixGroupIdentityChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H) :
    ∀ᶠ v : (Fin g × Bool → L) in 𝓝 0,
      surfaceRelationInChart chart ρ v = 0 ↔
        Weil.handleWord (exponentialGenerators L (fun j => (ρ (PresentedGroup.of j)).val) v)
          (List.finRange g) = 1 := by
  let u := fun j => (ρ (PresentedGroup.of j)).val
  let word := exponentialRelator L u (List.finRange g)
  have atZero : word 0 = 1 := by
    change (↑(Weil.handleWord (exponentialGenerators L u 0) (List.finRange g) : Aˣ) : A) = 1
    have rel : Weil.handleWord u (List.finRange g) = 1 :=
      Weil.representation_relation (H.subtype.comp ρ)
    rw [exponentialGenerators_zero, rel, Units.val_one]
  have hc : Tendsto word (𝓝 0) (𝓝 1) := atZero ▸
    (contDiffAt_exponentialRelator L u (List.finRange g) 0).continuousAt
  filter_upwards [hc.eventually chart.detectsIdentity] with v hv
  let lifts : Fin g × Bool → H :=
    fun j => ⟨exponentialGenerators L u v j, H.mul_mem (expMem (v j)) (ρ (PresentedGroup.of j)).property⟩
  have val : (Weil.handleWord lifts (List.finRange g)).val =
      Weil.handleWord (exponentialGenerators L u v) (List.finRange g) :=
    Weil.map_handleWord H.subtype lifts _
  have h := hv (Weil.handleWord lifts (List.finRange g)) (congrArg Units.val val)
  exact h.trans ⟨fun eq => Units.ext eq, fun eq => congrArg Units.val eq⟩

private theorem levelChartOfSurjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {D : E →L[ℝ] F}
    (hd : HasStrictFDerivAt f D 0) (onto : D.range = ⊤) (base : f 0 = 0) :
    ∃ e : OpenPartialHomeomorph E (F × D.ker), 0 ∈ e.source ∧ e 0 = (0,0) ∧
      ∀ v, (e v).1 = f v := by
  refine ⟨hd.implicitToOpenPartialHomeomorph _ _ onto,
    hd.mem_implicitToOpenPartialHomeomorph_source onto, ?_,
    hd.implicitToOpenPartialHomeomorph_fst onto⟩
  rw [hd.implicitToOpenPartialHomeomorph_self,base]

/-- With zero infinitesimal centralizer, the actual surface relation
has a local level chart modeled on the kernel of its differential. -/
theorem surfaceRepresentation_levelChart {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (chart : MatrixGroupIdentityChart H L)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) (ρ : Weil.SurfaceGroup g →* H)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    (pairing : L ≃ₗ[ℝ] Module.Dual ℝ L)
    (preserves : ∀ a x y, pairing (matrixAdjointOn H L inv a x) (matrixAdjointOn H L inv a y) =
      pairing x y)
    (centralizer : ∀ q : L, (∀ j, matrixAdjointOn H L inv (ρ (PresentedGroup.of j)) q = q) → q = 0) :
    ∃ e : OpenPartialHomeomorph (Fin g × Bool → L) (L × (surfaceRelationCLM H L inv ρ).ker),
      0 ∈ e.source ∧ e 0 = (0,0) ∧
      ∀ᶠ v : (Fin g × Bool → L) in 𝓝 0, (e v).1 = 0 ↔
        Weil.handleWord (exponentialGenerators L (fun j => (ρ (PresentedGroup.of j)).val) v)
          (List.finRange g) = 1 := by
  let D := surfaceRelationCLM H L inv ρ
  have surj : Function.Surjective D :=
    (surfaceRepresentation_relator_regular ρ (matrixAdjointOn H L inv) pairing
      preserves centralizer).2
  have onto : D.range = ⊤ := LinearMap.range_eq_top.mpr surj
  have hd := hasStrictFDerivAt_surfaceRelationInChart chart inv ρ
  have base : surfaceRelationInChart chart ρ 0 = 0 := by
    change chart.coordinate (↑(Weil.handleWord (exponentialGenerators L
      (fun j => (ρ (PresentedGroup.of j)).val) 0) (List.finRange g) : Aˣ) : A) = 0
    have rel : Weil.handleWord (fun j => (ρ (PresentedGroup.of j)).val) (List.finRange g) = 1 :=
      Weil.representation_relation (H.subtype.comp ρ)
    rw [exponentialGenerators_zero,rel,Units.val_one,chart.atOne]
  obtain ⟨e,hsource,he,hfst⟩ := levelChartOfSurjective hd onto base
  refine ⟨e,hsource,he,?_⟩
  filter_upwards [surfaceRelationInChart_zero_iff chart ρ expMem] with v hv
  rwa [hfst]

/-- Infinitesimal simultaneous conjugation, with values in the
kernel of the derivative of the surface relation. -/
def surfaceOrbitCLM {g : ℕ} (H : Subgroup Aˣ) (L : Submodule ℝ A)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) (ρ : Weil.SurfaceGroup g →* H) :
    L →L[ℝ] (surfaceRelationCLM H L inv ρ).ker := by
  let ad := matrixAdjointOn H L inv
  let O : L →ₗ[ℝ] (Fin g × Bool → L) :=
    LinearMap.pi fun j => LinearMap.id - (ad (ρ (PresentedGroup.of j))).toLinearMap
  refine (O.codRestrict ((surfaceRelationCLM H L inv ρ).ker) ?_).toContinuousLinearMap
  intro q
  change relatorDerivative ad (fun j => ρ (PresentedGroup.of j)) (List.finRange g)
    (fun j => q - ad (ρ (PresentedGroup.of j)) q) = 0
  rw [relatorDerivative_conjugation, Weil.representation_relation ρ, map_one]
  exact sub_self q

omit [CompleteSpace A] in
@[simp] theorem surfaceOrbitCLM_apply {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) (ρ : Weil.SurfaceGroup g →* H)
    (q : L) (j : Fin g × Bool) :
    (surfaceOrbitCLM H L inv ρ q).val j =
      q - matrixAdjointOn H L inv (ρ (PresentedGroup.of j)) q := rfl

/-- The orbit inclusion is the derivative of conjugation by the
matrix exponential on the actual surface generator values. -/
theorem surfaceOrbitCLM_hasRightDerivative {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) (ρ : Weil.SurfaceGroup g →* H)
    (q : L) (j : Fin g × Bool) :
    HasRightDerivative (fun t : ℝ =>
      exponentialUnit (t • q.val) * (ρ (PresentedGroup.of j)).val * (exponentialUnit (t • q.val))⁻¹)
      (((surfaceOrbitCLM H L inv ρ q).val j).val) := by
  rw [surfaceOrbitCLM_apply, Submodule.coe_sub,matrixAdjointOn_val]
  exact hasRightDerivative_exponentialConjugation q.val (ρ (PresentedGroup.of j)).val

omit [CompleteSpace A] in
/-- Orbit directions inject into the representation tangent if the
infinitesimal centralizer vanishes. -/
theorem surfaceOrbitCLM_injective {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) (ρ : Weil.SurfaceGroup g →* H)
    (centralizer : ∀ q : L, (∀ j, matrixAdjointOn H L inv (ρ (PresentedGroup.of j)) q = q) → q = 0) :
    Function.Injective (surfaceOrbitCLM H L inv ρ) := by
  change Function.Injective (surfaceOrbitCLM H L inv ρ).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  refine (Submodule.eq_bot_iff _).mpr fun q hq => ?_
  apply centralizer q
  intro j
  have zero : surfaceOrbitCLM H L inv ρ q = 0 := hq
  have eq := congrArg (fun z : (surfaceRelationCLM H L inv ρ).ker => z.val j) zero
  exact (sub_eq_zero.mp eq).symm

omit [CompleteSpace A] in
/-- A continuous projection onto the infinitesimal conjugation
directions gives a complementary tangent space inside the relation kernel. -/
theorem surfaceOrbitCLM_exists_leftInverse {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) (ρ : Weil.SurfaceGroup g →* H)
    (centralizer : ∀ q : L, (∀ j, matrixAdjointOn H L inv (ρ (PresentedGroup.of j)) q = q) → q = 0) :
    ∃ P : (surfaceRelationCLM H L inv ρ).ker →L[ℝ] L,
      P.comp (surfaceOrbitCLM H L inv ρ) = ContinuousLinearMap.id ℝ L := by
  let O := surfaceOrbitCLM H L inv ρ
  obtain ⟨P,hP⟩ := O.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (surfaceOrbitCLM_injective inv ρ centralizer))
  exact ⟨P.toContinuousLinearMap,ContinuousLinearMap.coe_inj.1 hP⟩

omit [CompleteSpace A] in
/-- The tangent to the representation equations splits as conjugation
directions and a continuous linear complement. -/
theorem surfaceOrbitCLM_exists_splitting {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) (ρ : Weil.SurfaceGroup g →* H)
    (centralizer : ∀ q : L, (∀ j, matrixAdjointOn H L inv (ρ (PresentedGroup.of j)) q = q) → q = 0) :
    let K := (surfaceRelationCLM H L inv ρ).ker
    ∃ S : Submodule ℝ K, ∃ direction : (L × S) ≃L[ℝ] K,
      ∀ z : L, ∀ s : S, direction (z,s) = surfaceOrbitCLM H L inv ρ z + s.val := by
  let K := (surfaceRelationCLM H L inv ρ).ker
  let O := surfaceOrbitCLM H L inv ρ
  obtain ⟨P,hP⟩ := surfaceOrbitCLM_exists_leftInverse inv ρ centralizer
  let S := P.ker
  have left (z : L) : P (O z) = z := DFunLike.congr_fun hP z
  let inverse (v : K) : L × S := (P v,⟨v - O (P v),by
    change P (v - O (P v)) = 0
    rw [map_sub,left,sub_self]⟩)
  let e : (L × S) ≃ₗ[ℝ] K :=
    { O.toLinearMap.coprod S.subtype with
      invFun := inverse
      left_inv := by
        rintro ⟨z,s⟩
        have clean : P (O z + s.val) = z := by
          rw [map_add,left,show P s.val = 0 from s.property,add_zero]
        apply Prod.ext
        · exact clean
        · apply Subtype.ext
          change O z + s.val - O (P (O z + s.val)) = s.val
          rw [clean]
          abel
      right_inv := by
        intro v
        change O (P v) + (v - O (P v)) = v
        abel }
  let continuousEquiv : (L × S) ≃L[ℝ] K :=
    { e with
      continuous_toFun := by
        change Continuous (fun q : L × S => O q.1 + q.2.val)
        exact (O.continuous.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
      continuous_invFun := by
        change Continuous inverse
        exact P.continuous.prodMk ((continuous_id.sub (O.continuous.comp P.continuous)).subtype_mk _) }
  dsimp only
  refine ⟨S,continuousEquiv,?_⟩
  intro z s
  change O z + s.val = O z + s.val
  rfl

section Stabilizer

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (R : SmoothUnitRepresentation A W) (w : W)

omit [FiniteDimensional ℝ A] in
/-- The stabilizer representation from flat transport supplies
the invariant Lie algebra for the relation map. -/
theorem SmoothUnitRepresentation.matrixAdjoint_mem (a : R.stabilizer w) (v : R.stabilizerLie w) :
    matrixAdjoint a.val v.val ∈ R.stabilizerLie w :=
  R.conjugate_mem_stabilizerLie a.property v.property

omit [FiniteDimensional ℝ A] in
/-- The exponential coordinates for the stabilizer take values in the
stabilizer group, including away from the identity. -/
theorem SmoothUnitRepresentation.exponentialUnit_mem (v : R.stabilizerLie w) :
    exponentialUnit v.val ∈ R.stabilizer w := by
  obtain ⟨g,hg,hval⟩ := R.exists_stabilizer_eq_exp v.property
  have eq : exponentialUnit v.val = g := Units.ext ((exponentialUnit_val v.val).trans hval.symm)
  exact eq.symm ▸ hg

/-- A differentiable family of stabilizer-valued surface representations
gives a right-translated Lie algebra tangent in the kernel of the actual
relation map. The matrix derivatives are the derivatives of its generator
values, with the corresponding right translation. -/
theorem SmoothUnitRepresentation.surfaceFamily_hasLieTangent {g : ℕ}
    (family : ℝ → Weil.SurfaceGroup g →* R.stabilizer w)
    (d : Fin g × Bool → A)
    (derivative : ∀ j, HasDerivAt (fun t => ((family t (PresentedGroup.of j)).val : A)) (d j) 0) :
    let D := surfaceRelationCLM (R.stabilizer w) (R.stabilizerLie w) (R.matrixAdjoint_mem w) (family 0)
    ∃ v : Fin g × Bool → R.stabilizerLie w, D v = 0 ∧
      ∀ j, d j = v j * ((family 0 (PresentedGroup.of j)).val : A) := by
  let ρ := fun t => (R.stabilizer w).subtype.comp (family t)
  let u := fun j => ρ 0 (PresentedGroup.of j)
  let v (j : Fin g × Bool) : R.stabilizerLie w :=
    ⟨d j * (↑(u j)⁻¹ : A), R.rightDerivative_mem_stabilizerLie (derivative j)
      (Eventually.of_forall fun t => (family t (PresentedGroup.of j)).property)⟩
  have equation (j : Fin g × Bool) : d j = (v j : A) * (u j : A) := by
    change _ = (d j * (↑(u j)⁻¹ : A)) * (u j : A)
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have rightDeriv (j : Fin g × Bool) :
      HasRightDerivative (fun t => ρ t (PresentedGroup.of j)) (v j : A) := by
    change HasDerivAt (fun t => (ρ t (PresentedGroup.of j) : A)) ((v j : A) * (u j : A)) 0
    rw [← equation j]
    exact derivative j
  have zero := HasRightDerivative.surfaceFamily_mem_ker ρ (fun j => (v j : A)) rightDeriv
  refine ⟨v,?_,equation⟩
  apply Subtype.ext
  exact (relatorDerivative_matrixAdjointOn_val (R.stabilizer w) (R.stabilizerLie w)
    (R.matrixAdjoint_mem w) _ _ v).trans zero

end Stabilizer

end NonlinearHodge.PaperGeometry.RelativeHolonomy