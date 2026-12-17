import ComplexFiberBundle.Geometry.PeriodMaps.PeriodDolbeaultQuotient
import ComplexFiberBundle.Geometry.HiggsBundles.HiggsAtlasDescent
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-! # The nonlinear rank-one Higgs field on the Dolbeault period quotient -/

noncomputable section
open CategoryTheory Set VectorField
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates

universe u
variable {k : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Z" => (Fin k → ℂ)
local notation "W" => E × (Z × Z)
local notation "IE" => 𝓘(ℂ,E)
local notation "IW" => 𝓘(ℂ,W)

variable (π : E → MarkedPeriodMatrix k)

/-- The holomorphic cotangent coefficient `-(i/2) (dπ(u)) p` and its
zero components in the base and momentum directions. -/
def periodCotangentTheta (w : W) : E →L[ℂ] W :=
  let D := fderiv ℂ π w.1
  let C (i j : Fin k) : E →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp D)
  let L : E →L[ℂ] Z := ContinuousLinearMap.pi fun i =>
    (-(Complex.I / 2)) • ∑ j, (w.2.2 j) • C i j
  (0 : E →L[ℂ] E).prod (L.prod 0)

theorem periodCotangentTheta_apply (w : W) (u : E) :
    periodCotangentTheta π w u =
      (0,((fun i => -(Complex.I / 2) *
        ∑ j, (fderiv ℂ π w.1 u) i j * w.2.2 j),0)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i
      simp [periodCotangentTheta,mul_comm]
    · rfl

/-- The real period formula and the holomorphic cotangent field are the
same vector in the two local models. -/
theorem periodCotangentTheta_real (b u : E) (z : Coordinates (Fin k → ℝ)) :
    periodCotangentTheta π (b,complexCotangentEquiv z) u =
      (0,complexCotangentEquiv
        (pulledHiggs (periodMatrixParts (fderiv ℂ π b u)).1
          (periodMatrixParts (fderiv ℂ π b u)).2 z.2)) := by
  rw [periodCotangentTheta_apply]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i
      apply Complex.ext <;>
        simp [complexCotangentEquiv,complexPeriodCoordinates,complexCoordinate,pulledHiggs,realHiggs,
          structureB,periodMatrixParts,matrixCoefficientPart,Complex.mul_re,Complex.mul_im,
          Complex.div_ofNat_re,Complex.div_ofNat_im,Finset.sum_add_distrib,Finset.sum_sub_distrib] <;>
        ring
    · funext i
      apply Complex.ext <;> simp [complexCotangentEquiv,complexPeriodCoordinates,complexCoordinate,
        pulledHiggs,realHiggs,structureB]

private theorem rawTest_differentiable (hπ : ContDiff ℂ ⊤ π) (w : W)
    (v : E → E) (hv : DifferentiableAt ℂ v w.1) :
    DifferentiableAt ℂ (fun z : W => periodCotangentTheta π z (v z.1)) w := by
  have df := ((hπ.contDiffAt (x := w.1)).fderiv_right (m := 1) le_top).differentiableAt one_ne_zero
  have d := (df.comp w differentiableAt_fst).clm_apply (hv.comp w differentiableAt_fst)
  have h (i : Fin k) : DifferentiableAt ℂ (fun z : W =>
      -(Complex.I / 2) * ∑ j, (fderiv ℂ π z.1 (v z.1)) i j * z.2.2 j) w := by
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro j _
    have hj := (differentiableAt_pi.mp (differentiableAt_pi.mp d i) j)
    have pp : DifferentiableAt ℂ (fun z : W => z.2.2) w :=
      (differentiableAt_snd (p := w.2)).comp w differentiableAt_snd
    have hp : DifferentiableAt ℂ (fun z : W => z.2.2 j) w :=
      (ContinuousLinearMap.proj j : Z →L[ℂ] ℂ).differentiableAt.comp w pp
    exact hj.mul hp
  simp only [periodCotangentTheta_apply]
  exact (differentiableAt_const (0 : E)).prodMk ((differentiableAt_pi.mpr h).prodMk
    (differentiableAt_const (0 : Z)))

private theorem rawTest_direction_zero (hπ : ContDiff ℂ ⊤ π) (w : W)
    (v u : E → E) (hv : DifferentiableAt ℂ v w.1) :
    fderiv ℂ (fun z : W => periodCotangentTheta π z (v z.1)) w
      (periodCotangentTheta π w (u w.1)) = 0 := by
  let a := periodCotangentTheta π w (u w.1)
  let line (t : ℂ) := w + t • a
  let F (z : W) := periodCotangentTheta π z (v z.1)
  have hline : HasFDerivAt line ((ContinuousLinearMap.id ℂ ℂ).smulRight a) 0 := by
    have h := ((ContinuousLinearMap.id ℂ ℂ).smulRight a).hasFDerivAt (x := (0 : ℂ))
    exact h.const_add w
  have hz : line 0 = w := by simp [line]
  have d : DifferentiableAt ℂ F (line 0) := by rw [hz]; exact rawTest_differentiable π hπ w v hv
  have h := (d.hasFDerivAt.comp (0 : ℂ) hline).fderiv
  have e : F ∘ line = fun _ => F w := by
    funext t
    have base : (line t).1 = w.1 := by simp [line,a,periodCotangentTheta_apply]
    have moment : (line t).2.2 = w.2.2 := by simp [line,a,periodCotangentTheta_apply]
    change periodCotangentTheta π (line t) (v (line t).1) = periodCotangentTheta π w (v w.1)
    simp only [periodCotangentTheta_apply,base,moment]
  rw [e,fderiv_const_apply, hz] at h
  have hh := congrArg (fun D : ℂ →L[ℂ] W => D 1) h
  simpa only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using hh.symm

/-- The holomorphic model space regarded as a complex manifold. -/
def vectorComplexManifold (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [SecondCountableTopology V] : ComplexManifold.{u} where
  carrier := V
  model := V
  charted := inferInstance
  smoothAtlas := inferInstance
  hausdorff := inferInstance
  countableBasis := inferInstance

variable [FiniteDimensional ℂ E] [SecondCountableTopology E]
local notation "B" => vectorComplexManifold E
local notation "A" => vectorComplexManifold W

omit [FiniteDimensional ℂ E] [SecondCountableTopology E] in
private theorem test_differentiable (O : Set E) (hO : IsOpen O) (v : E → E)
    (hv : MDifferentiableOn IE (ModelWithCorners.tangent IE) (fun b => (⟨b,v b⟩ : TangentBundle IE E)) O)
    (b : E) (hb : b ∈ O) : DifferentiableAt ℂ v b := by
  have h := (hv b hb).mdifferentiableAt (hO.mem_nhds hb)
  have hs : ContMDiff (ModelWithCorners.tangent IE) IE 1 (fun t : TangentBundle IE E => t.2) :=
    contMDiff_snd_tangentBundle_modelSpace E IE
  exact mdifferentiableAt_iff_differentiableAt.mp ((hs.mdifferentiableAt one_ne_zero).comp b h)

/-- The rank-one nonlinear Higgs object on the holomorphic cotangent
representatives before quotienting by the period lattice. -/
def cotangentHiggs (hπ : ContDiff ℂ ⊤ π) : HiggsMorphisms.Object B where
  total := A
  projection := ⟨Prod.fst,(ContinuousLinearMap.fst ℂ E (Z × Z)).differentiable.mdifferentiable⟩
  surj b := ⟨(b,0),rfl⟩
  submersive w u := ⟨(u,0),by
    change mfderiv IW IE (ContinuousLinearMap.fst ℂ E (Z × Z)) w (u,0) = _
    erw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
    rfl⟩
  theta := periodCotangentTheta π
  vertical w u := by
    change mfderiv IW IE (ContinuousLinearMap.fst ℂ E (Z × Z)) w (periodCotangentTheta π w u) = 0
    erw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv,periodCotangentTheta_apply]
    rfl
  holomorphic O hO v hv w hw := by
    change MDifferentiableWithinAt IW (ModelWithCorners.tangent IW)
      (fun z : W => (⟨z,periodCotangentTheta π z (v z.1)⟩ : TangentBundle IW W))
      (Prod.fst ⁻¹' O) w
    have d := rawTest_differentiable π hπ w v (test_differentiable (E := E) O hO v hv w.1 hw)
    let z₀ : W := w
    have dd : MDifferentiableAt IW IW (fun z : W => periodCotangentTheta π z (v z.1)) z₀ :=
      mdifferentiableAt_iff_differentiableAt.mpr d
    apply (mdifferentiableWithinAt_totalSpace IW _).mpr
    refine ⟨mdifferentiableWithinAt_id,?_⟩
    refine dd.mdifferentiableWithinAt.congr_of_mem ?_ hw
    intro z _
    change tangentCoordChange IW z₀ z z (periodCotangentTheta π z (v z.1)) =
      periodCotangentTheta π z (v z.1)
    simp
  commutation O hO v u hv hu w hw := by
    let F (z : W) := periodCotangentTheta π z (v z.1)
    let G (z : W) := periodCotangentTheta π z (u z.1)
    have b : mlieBracket IW F G = lieBracket ℂ F G := by
      erw [← mlieBracketWithin_univ,mlieBracketWithin_eq_lieBracketWithin,lieBracketWithin_univ]
    let z₀ : W := w
    change mlieBracket IW F G z₀ = (0 : W)
    erw [b]
    change fderiv ℂ G z₀ (F z₀) - fderiv ℂ F z₀ (G z₀) = 0
    erw [rawTest_direction_zero π hπ w u v (test_differentiable (E := E) O hO u hu w.1 hw),
      rawTest_direction_zero π hπ w v u (test_differentiable (E := E) O hO v hv w.1 hw),sub_self]

section Quotient

variable (X : E → FamilyEnd k) (Y : E → (FamilyEnd k)ˣ)
variable (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
variable (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val)
variable (hX : Continuous X) (hY : Continuous Y) (hπ : ContDiff ℂ ⊤ π)
local notation "Q" => Quotient (Setoid.ker (familyPeriodUnits X Y))

/-- The complex Dolbeault manifold of the marked period family. -/
def dolbeaultPeriodManifold : ComplexManifold.{u} where
  carrier := Q
  model := W
  charted := dolbeaultChartedSpace X Y hX hY
  smoothAtlas := dolbeaultQuotient_manifold π X Y hx hy hX hY hπ
  hausdorff := (familyQuotientHomeomorph X Y hX hY).symm.t2Space
  countableBasis := by
    letI : SecondCountableTopology ℂˣ := Units.isOpenEmbedding_val.isInducing.secondCountableTopology
    exact (familyQuotientHomeomorph X Y hX hY).isInducing.secondCountableTopology

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)

/-- Projection of a Dolbeault point to the marked base. -/
def dolbeaultPeriodBase : Q → E :=
  Quotient.lift (s := Setoid.ker (familyPeriodUnits X Y)) Prod.fst (fun a b eq => by
    have h : familyPeriodUnits X Y a = familyPeriodUnits X Y b := eq
    exact congrArg (fun z : E × ((Fin k → ℂˣ) × (Fin k → ℂˣ)) => z.1) h)

omit [FiniteDimensional ℂ E] [SecondCountableTopology E] in
private theorem translation_theta (m n : Fin k → ℤ) (w : W) (u : E) :
    periodCotangentTheta π (dolbeaultTranslation π m n w) u = periodCotangentTheta π w u := by
  simp only [periodCotangentTheta_apply,dolbeaultTranslation]

omit [FiniteDimensional ℂ E] [SecondCountableTopology E] in
private theorem translation_mfderiv_theta (hπ : ContDiff ℂ ⊤ π) (m n : Fin k → ℤ) (w : W) (u : E) :
    mfderiv IW IW (dolbeaultTranslation π m n) w (periodCotangentTheta π w u) =
      periodCotangentTheta π w u := by
  let g (b : E) : W := (0,(dolbeaultTranslation π m n (b,0)).2)
  have hs : ContDiff ℂ ⊤ g :=
    contDiff_const.prodMk (contDiff_snd.comp ((dolbeaultTranslation_holomorphic π hπ m n).comp
      (contDiff_id.prodMk contDiff_const)))
  have eq : dolbeaultTranslation π m n = fun w : W => w + g w.1 := by
    funext z
    apply Prod.ext
    · simp [g,dolbeaultTranslation]
    · apply Prod.ext <;> simp [g,dolbeaultTranslation]
  have hs' := ((hs.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp w
    (ContinuousLinearMap.fst ℂ E (Z × Z)).hasFDerivAt)
  have h := ((hasFDerivAt_id w).add hs').fderiv
  rw [mfderiv_eq_fderiv,eq]
  change fderiv ℂ (id + g ∘ (ContinuousLinearMap.fst ℂ E (Z × Z))) w
    (periodCotangentTheta π w u) = _
  rw [h]
  simp [periodCotangentTheta_apply]

omit [FiniteDimensional ℂ E] [SecondCountableTopology E] in
private theorem dolbeaultTheta_compatible
    (hx : ∀ b, (periodMatrixParts (π b)).1 = X b)
    (hy : ∀ b, (periodMatrixParts (π b)).2 = (Y b).val)
    (hX : Continuous X) (hY : Continuous Y) (hπ : ContDiff ℂ ⊤ π)
    (a b : W) (e : dolbeaultQuotientMap X Y a = dolbeaultQuotientMap X Y b) (u : E) :
    letI := dolbeaultChartedSpace X Y hX hY
    mfderiv IW IW (dolbeaultQuotientMap X Y) a (periodCotangentTheta π a u) =
      mfderiv IW IW (dolbeaultQuotientMap X Y) b (periodCotangentTheta π b u) := by
  letI := dolbeaultChartedSpace X Y hX hY
  let q := dolbeaultQuotientMap X Y
  have loc : IsLocalDiffeomorph IW IW ⊤ q :=
    dolbeaultQuotientMap_localDiffeomorph π X Y hx hy hX hY hπ
  obtain ⟨m,n,rfl⟩ := (dolbeaultQuotientMap_eq_iff π X Y hx hy a b).1 e
  let g : W → W := dolbeaultTranslation π m n
  have hc : q ∘ g = q := dolbeaultTranslation_preserves π X Y hx hy m n
  have dg : MDifferentiableAt IW IW g a :=
    (dolbeaultTranslation_holomorphic π hπ m n).contDiffAt.differentiableAt (by simp) |>.mdifferentiableAt
  have H := mfderiv_comp_apply a ((loc (g a)).mdifferentiableAt (by simp)) dg (periodCotangentTheta π a u)
  rw [hc] at H
  change mfderiv IW IW q a (periodCotangentTheta π a u) =
    mfderiv IW IW q (g a)
      (mfderiv IW IW g a (periodCotangentTheta π a u)) at H
  change mfderiv IW IW q a (periodCotangentTheta π a u) =
    mfderiv IW IW q (g a) (periodCotangentTheta π (g a) u)
  have e' : mfderiv IW IW g a (periodCotangentTheta π a u) =
      periodCotangentTheta π (g a) u :=
    (translation_mfderiv_theta π hπ m n a u).trans (translation_theta π m n a u).symm
  rwa [e'] at H

/-- The quotient B-model as a genuine nonlinear Higgs bundle, with the
Higgs coefficient descended from the holomorphic cotangent model. -/
def periodDolbeaultHiggs : HiggsMorphisms.Object B := by
  let M := dolbeaultPeriodManifold π X Y hx hy hX hY hπ
  let C := cotangentHiggs π hπ
  let q : C.total.carrier → M.carrier := dolbeaultQuotientMap X Y
  let p : M.carrier → (vectorComplexManifold E).carrier := dolbeaultPeriodBase X Y
  have loc : IsLocalDiffeomorph J(C.total) J(M) ⊤ q :=
    dolbeaultQuotientMap_localDiffeomorph π X Y hx hy hX hY hπ
  have onto : Function.Surjective q := dolbeaultQuotientMap_surjective X Y
  have sections : HiggsMorphisms.LocalSections C.total M q := by
    refine ⟨fun x => ?_⟩
    obtain ⟨w,rfl⟩ := onto x
    exact ⟨(loc w).localInverse,(loc w).mdifferentiableAt_localInverse (by simp),
      (loc w).localInverse_eventuallyEq_right⟩
  have pHol : MDifferentiable J(M) J(B) p := by
    apply HiggsMorphisms.holomorphic_of_lift q sections
    exact C.projection.holomorphic
  let proj : ComplexManifold.HolomorphicMap M B := ⟨p,pHol⟩
  exact HiggsMorphisms.descendCover C M q proj loc onto (fun _ => rfl)
    (dolbeaultTheta_compatible π X Y hx hy hX hY hπ)

/-- The actual quotient Higgs field is the derivative of the
uniformization applied to the cotangent formula. -/
theorem periodDolbeaultHiggs_on_representative (w : W) (u : E) :
    let D := periodDolbeaultHiggs π X Y hx hy hX hY hπ
    let q : (vectorComplexManifold W).carrier → D.total.carrier := dolbeaultQuotientMap X Y
    D.theta (q w) u =
      mfderiv J(vectorComplexManifold W) J(D.total) q w (periodCotangentTheta π w u) :=
  HiggsMorphisms.descendedTheta_on_lift (cotangentHiggs π hπ)
    (dolbeaultPeriodManifold π X Y hx hy hX hY hπ) (dolbeaultQuotientMap X Y)
    (dolbeaultQuotientMap_surjective X Y)
    (dolbeaultTheta_compatible π X Y hx hy hX hY hπ) w u

end Quotient

end NonlinearHodge.PaperGeometry.PeriodCoordinates
