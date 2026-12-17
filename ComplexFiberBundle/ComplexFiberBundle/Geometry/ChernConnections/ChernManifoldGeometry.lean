import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldSmooth
import ComplexFiberBundle.Geometry.ChernConnections.GlobalChernComponents
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! # Relative holomorphicity of the Chern lift -/

noncomputable section

open Complex Filter Set Bundle
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.ChernConnection

variable {Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℂ,V) ∞ Y]

local notation "JY" => 𝓘(ℂ,V)
local notation "TY" => (ModelWithCorners.tangent JY)

/-- Complex linear combinations of holomorphic vector fields are
holomorphic as sections of the fiber tangent bundle. -/
private theorem holomorphic_section_add_smul (u v : Y → V) (c : ℂ)
    (hu : ContMDiff JY TY ∞ (fun y => (⟨y,u y⟩ : TangentBundle JY Y)))
    (hv : ContMDiff JY TY ∞ (fun y => (⟨y,v y⟩ : TangentBundle JY Y))) :
    ContMDiff JY TY ∞ (fun y => (⟨y,u y + c • v y⟩ : TangentBundle JY Y)) := by
  intro z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiffAt_id,?_⟩
  let τ := trivializationAt V (TangentSpace JY) z
  have h₁ := (Bundle.contMDiffAt_totalSpace_iff.mp (hu z)).2
  have h₂ := (Bundle.contMDiffAt_totalSpace_iff.mp (hv z)).2
  have hc : ContMDiffAt JY 𝓘(ℂ,ℂ) ∞ (fun _ => c) z := contMDiffAt_const
  apply (h₁.add (hc.smul h₂)).congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V (TangentSpace JY) z)] with y hy
  let L : V →ₗ[ℂ] V := τ.linearMapAt ℂ y
  have heq (w : V) : L w = (τ (⟨y,w⟩ : TangentBundle JY Y)).2 := by
    simpa only [if_pos hy] using!
      (Trivialization.linearMapAt_apply (R := ℂ) τ (show TangentSpace JY y from w))
  change (τ (⟨y,u y + c • v y⟩ : TangentBundle JY Y)).2 =
    (τ (⟨y,u y⟩ : TangentBundle JY Y)).2 + c • (τ (⟨y,v y⟩ : TangentBundle JY Y)).2
  rw [← heq, ← heq, ← heq, L.map_add, L.map_smul]

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {K : Submodule ℝ (Y → V)} (direct : ∀ a : K, I • a.val ∈ K → a = 0)

/-- The conjugated coefficient gives a holomorphic tangent section on
the entire fiber, with no global coordinate chart on the fiber. -/
theorem manifold_conjugate_coefficient_holomorphic
    (fields : ∀ a : K, ContMDiff JY TY ∞ (fun z => (⟨z,a.val z⟩ : TangentBundle JY Y)))
    (w : ComplexSpan K) :
    ContMDiff JY TY ∞
      (fun z => (⟨z,(conjugate K direct w).val z⟩ : TangentBundle JY Y)) := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (split K direct).surjective w
  rw [conjugate_split]
  exact holomorphic_section_add_smul a.val (-b).val I (fields a) (fields (-b))

variable {X S E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {Γ : X → Set (E × E)} (F : FullUnitaryAtlas (B := B) K f Γ ι)

/-- Relative holomorphicity in the given unitary frames. The vertical
coefficient of the (1,0) lift is a holomorphic section on each fiber. -/
theorem FullUnitaryAtlas.relative_holomorphic
    (fields : ∀ a : K, ContMDiff JY TY ∞ (fun z => (⟨z,a.val z⟩ : TangentBundle JY Y)))
    (i : ι) (s : S) (b : B) :
    ContMDiff JY TY ∞
      (fun z => (⟨z,(conjugate K direct (F.coeff i s b)).val z⟩ : TangentBundle JY Y)) :=
  manifold_conjugate_coefficient_holomorphic direct fields (F.coeff i s b)




section Components

open ComplexConnections

local notation "IX" => 𝓘(ℝ,E)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,B) 𝓘(ℝ,V))

/-- The (1,0) vector written as the real and imaginary components of
the intrinsic complexification of the total tangent. -/
def FullUnitaryAtlas.horizontal10 (x : X) (b : B) : E × E :=
  ((1/2 : ℝ) • F.horizontal direct x b, -((1/2 : ℝ) • F.horizontal direct x (I • b)))

omit [IsManifold 𝓘(ℂ,V) ∞ Y] in
theorem FullUnitaryAtlas.horizontal_in_frame
    (i : ι) {x : X} (hx : x ∈ (F.frame i).map.source) (b : B) :
    (show E →L[ℝ] (B × V) from mfderiv IX IP (F.frame i).map x) (F.horizontal direct x b) =
      (b,F.realCoefficient direct i (f x) b ((F.frame i).map x).2) := by
  rw [F.horizontal_eq direct i hx]
  exact (F.frame i).deriv_inverse_right hx _

omit [IsManifold 𝓘(ℂ,V) ∞ Y] in
/-- The actual (1,0) lift has the conjugated vertical coefficient in a
unitary frame. The second block is the conjugate of the prescribed
Dolbeault coefficient. -/
theorem FullUnitaryAtlas.horizontal10_in_frame [IsScalarTower ℝ ℂ B]
    (i : ι) {x : X} (hx : x ∈ (F.frame i).map.source) (b : B) :
    let d : E →L[ℝ] (B × V) := mfderiv IX IP (F.frame i).map x
    let z := ((F.frame i).map x).2
    complexifiedValue (d (F.horizontal10 direct x b).1) (d (F.horizontal10 direct x b).2) =
      ((b,(conjugate K direct (F.coeff i (f x) b)).val z),
        toConj (0,(F.coeff i (f x) b).val z)) := by
  dsimp only [FullUnitaryAtlas.horizontal10]
  let d : E →L[ℝ] (B × V) := mfderiv IX IP (F.frame i).map x
  let z := ((F.frame i).map x).2
  let A := fun t : B => (conjugate K direct (F.coeff i (f x) t)).val z
  let C := fun t : B => (F.coeff i (f x) t).val z
  change complexifiedValue (d ((1/2 : ℝ) • F.horizontal direct x b))
    (d (-((1/2 : ℝ) • F.horizontal direct x (I • b)))) = ((b,A b), toConj (0,C b))
  have h (t : B) : d (F.horizontal direct x t) = (t,A t + C t) :=
    F.horizontal_in_frame direct i hx t
  rw [d.map_smul, d.map_neg, d.map_smul, h, h]
  have hC : (F.coeff i (f x) (I • b)).val = (-I) • (F.coeff i (f x) b).val := by
    simpa only [Complex.star_def, Complex.conj_I] using F.coeff_smul i (f x) I b
  have hA : (conjugate K direct (F.coeff i (f x) (I • b))).val =
      I • (conjugate K direct (F.coeff i (f x) b)).val := by
    simpa only [star_neg, Complex.star_def, Complex.conj_I, neg_neg] using
      conjugate_of_smul direct (-I) hC
  have h₁ : (b,A b + C b) = (b,A b) + (0,C b) := Prod.ext (add_zero b).symm rfl
  have h₂ : (I • b,A (I • b) + C (I • b)) = I • (b,A b) - I • ((0 : B),C b) := by
    refine Prod.ext ?_ ?_
    · change I • b = I • b - I • (0 : B)
      simp
    · change (conjugate K direct (F.coeff i (f x) (I • b))).val z +
        (F.coeff i (f x) (I • b)).val z = I • A b - I • C b
      rw [hA,hC]
      simp only [Pi.smul_apply,neg_smul,sub_eq_add_neg]
      rfl
  rw [h₁,h₂,complexifiedValue_split_pair]

end Components

section Realification

variable [IsManifold 𝓘(ℝ,V) ∞ Y]

local notation "IY" => 𝓘(ℝ,V)
local notation "RY" => (ModelWithCorners.tangent IY)

omit [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,V) ∞ Y] in
/-- A complex smooth map from a complex manifold to its model space is
real smooth in the same charts. -/
private theorem contMDiffAt_real_of_holomorphic {u : Y → V} {z : Y}
    (hu : ContMDiffAt JY JY ∞ u z) : ContMDiffAt IY IY ∞ u z := by
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff] at hu ⊢
  exact ⟨hu.1,hu.2.restrict_scalars ℝ⟩

/-- The real tangent field of a holomorphic vector field is smooth in
the real atlas underlying the given complex one. -/
theorem holomorphic_field_smooth_real (a : Y → V)
    (ha : ContMDiff JY TY ∞ (fun z => (⟨z,a z⟩ : TangentBundle JY Y))) :
    ContMDiff IY RY ∞ (fun z => (⟨z,a z⟩ : TangentBundle IY Y)) := by
  intro z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiffAt_id,?_⟩
  let cc : Y → V :=
    fun y => (trivializationAt V (TangentSpace JY) z (⟨y,a y⟩ : TangentBundle JY Y)).2
  have hc : ContMDiffAt JY JY ∞ cc z := (Bundle.contMDiffAt_totalSpace_iff.mp (ha z)).2
  apply (contMDiffAt_real_of_holomorphic hc).congr_of_eventuallyEq
  have hz := (chartAt V z).open_source.mem_nhds (mem_chart_source V z)
  filter_upwards [hz] with y hy
  change tangentCoordChange IY y z y (a y) = tangentCoordChange JY y z y (a y)
  have hd : MDifferentiableAt JY JY (chartAt V z) y :=
    ((contMDiffOn_chart (I := JY) (n := ∞) (x := z)).contMDiffAt
      ((chartAt V z).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have he := congrArg (fun A : V →L[ℝ] V => A (a y)) (mfderiv_real_of_holomorphic hd).mfderiv
  rw [mfderiv_chartAt_eq_tangentCoordChange hy] at he
  have cr := mfderiv_chartAt_eq_tangentCoordChange (I := JY) hy
  exact he.trans (congrArg (fun A : V →L[ℂ] V => A (a y)) cr)

end Realification


section SmoothLift

variable [IsManifold 𝓘(ℝ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,E) ∞ X]
  [FiniteDimensional ℝ K] [FiniteDimensional ℝ V]

/-- Smoothness of the intrinsic Chern lift with the original
holomorphic vector fields as input. Real smoothness of those fields
follows from the scalar restriction in the tangent charts. -/
theorem FullUnitaryAtlas.chern_from_holomorphic_fields
    (proj : C(X,S)) (hproj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ proj)
    (G : FullUnitaryAtlas (B := B) K (proj : X → S) Γ ι)
    (smooth : ∀ i, G.OperatorSmooth i)
    (fields : ∀ a : K, ContMDiff JY TY ∞ (fun z => (⟨z,a.val z⟩ : TangentBundle JY Y))) :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,B)) 𝓘(ℝ,E).tangent ∞
      (fun p : TotalSpace B (proj *ᵖ (TangentSpace 𝓘(ℝ,B))) =>
        (⟨p.proj,FullUnitaryAtlas.horizontal (E := E) direct G p.proj p.snd⟩ :
          TangentBundle 𝓘(ℝ,E) X)) :=
  FullUnitaryAtlas.horizontal_smooth direct proj hproj G smooth
    (fun a => holomorphic_field_smooth_real a.val (fields a))

end SmoothLift

section Metric

variable [IsManifold 𝓘(ℝ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S]

local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "RTY" => (ModelWithCorners.tangent IY)
local notation "Iprod" => 𝓘(ℝ,B × V)

/-- The coordinates of a field in the real tangent trivialization at
the center of a fiber chart. -/
def fiberFieldInCoordinates (j : V → Y) (z : V) (v : Y → V) (w : V) : V :=
  (trivializationAt V (TangentSpace IY) (j z) (⟨j w,v (j w)⟩ : TangentBundle IY Y)).2

/-- The vertical component of the real Chern lift in a product of base
and fiber coordinates. The base input is a section of the true base
tangent bundle along the inverse base chart. -/
def FullUnitaryAtlas.realCoefficientInCoordinates
    (i : ι) (v : B → TangentBundle IS S) (j : V → Y) (z : V) (p : B × V) : V :=
  fiberFieldInCoordinates j z (F.realCoefficient direct i (v p.1).proj (v p.1).snd) p.2

omit [IsManifold 𝓘(ℂ,V) ∞ Y] in
/-- A smooth base tangent section and a smooth inverse fiber chart
give differentiable lift coefficients in their real product chart. -/
theorem FullUnitaryAtlas.realCoefficientInCoordinates_differentiableAt
    [FiniteDimensional ℝ K] [FiniteDimensional ℝ V]
    (i : ι) (smooth : F.OperatorSmooth i)
    (fields : ∀ a : K, ContMDiff IY RTY ∞ (fun z => (⟨z,a.val z⟩ : TangentBundle IY Y)))
    {v : B → TangentBundle IS S} {j : V → Y} {p : B × V}
    (hv : ContMDiffAt IS TS ∞ v p.1) (hj : ContMDiffAt IY IY ∞ j p.2)
    (hp : ((v p.1).proj,j p.2) ∈ (F.frame i).map.target) :
    DifferentiableAt ℝ (F.realCoefficientInCoordinates direct i v j p.2) p := by
  let W : Set (TangentBundle IS S × Y) := {q | (q.1.proj,q.2) ∈ (F.frame i).map.target}
  have openW : IsOpen W := (F.frame i).map.open_target.preimage
    (((FiberBundle.continuous_proj B (TangentSpace IS)).comp continuous_fst).prodMk continuous_snd)
  let t : B × V → TangentBundle IS S × Y := fun q => (v q.1,j q.2)
  have hfst : ContMDiffAt Iprod IS ∞ Prod.fst p := contDiff_fst.contMDiff p
  have hsnd : ContMDiffAt Iprod IY ∞ Prod.snd p := contDiff_snd.contMDiff p
  have ht : ContMDiffAt Iprod (ModelWithCorners.prod TS IY) ∞ t p :=
    (hv.comp p hfst).prodMk (hj.comp p hsnd)
  have hs := (F.smooth_realCoefficient direct i smooth fields).contMDiffAt
    (openW.mem_nhds (show t p ∈ W from hp))
  have h := hs.comp p ht
  have c := Bundle.contMDiffAt_totalSpace_iff.mp h
  exact c.2.contDiffAt.differentiableAt (by simp)

omit [IsManifold 𝓘(ℂ,V) ∞ Y] in
/-- The real Chern connection preserves the fiber metric in unitary
product coordinates. In these coordinates the model form has no base
dependence, and the real coefficient on the fixed fiber is an
infinitesimal symmetry. -/
theorem FullUnitaryAtlas.preserves_fiberForm_in_coordinates
    [FiniteDimensional ℝ K] [FiniteDimensional ℝ V]
    (i : ι) (smooth : F.OperatorSmooth i)
    (fields : ∀ a : K, ContMDiff IY RTY ∞ (fun z => (⟨z,a.val z⟩ : TangentBundle IY Y)))
    {v : B → TangentBundle IS S} {j : V → Y} {p : B × V}
    (hv : ContMDiffAt IS TS ∞ v p.1) (hj : ContMDiffAt IY IY ∞ j p.2)
    (hp : ((v p.1).proj,j p.2) ∈ (F.frame i).map.target)
    (form : V → V →L[ℝ] V →L[ℝ] ℝ)
    (hform : ∀ u w, DifferentiableAt ℝ (fun z => form z u w) p.2)
    (symmetry : ∀ a : K, ∀ u w : V,
      UnitaryProduct.lieDerivative form (fiberFieldInCoordinates j p.2 a.val) p.2 u w = 0)
    (b : B) (u w : V) :
    UnitaryProduct.horizontalLieDerivative form (F.realCoefficientInCoordinates direct i v j p.2)
      b p u w = 0 := by
  apply UnitaryProduct.preserves_of_vertical_symmetry
    (F.realCoefficientInCoordinates_differentiableAt direct i smooth fields hv hj hp) hform
  exact symmetry ⟨_, F.realCoefficient_mem direct i (v p.1).proj (v p.1).snd⟩


/-- The vertical Lie derivative vanishes on arbitrary differentiable
vertical test fields and for a varying base vector field. -/
theorem FullUnitaryAtlas.preserves_fiberForm_on_fields
    [FiniteDimensional ℝ K] [FiniteDimensional ℝ V]
    (i : ι) (smooth : F.OperatorSmooth i)
    (fields : ∀ a : K, ContMDiff JY TY ∞ (fun z => (⟨z,a.val z⟩ : TangentBundle JY Y)))
    {v : B → TangentBundle IS S} {j : V → Y} {p : B × V}
    (hv : ContMDiffAt IS TS ∞ v p.1) (hj : ContMDiffAt IY IY ∞ j p.2)
    (hp : ((v p.1).proj,j p.2) ∈ (F.frame i).map.target)
    (form : V → V →L[ℝ] V →L[ℝ] ℝ) (hform : DifferentiableAt ℝ form p.2)
    (symmetry : ∀ a : K, ∀ u w : V,
      UnitaryProduct.lieDerivative form (fiberFieldInCoordinates j p.2 a.val) p.2 u w = 0)
    (b : B → B) (hb : DifferentiableAt ℝ b p.1)
    (U W : B × V → V) (hU : DifferentiableAt ℝ U p) (hW : DifferentiableAt ℝ W p) :
    UnitaryProduct.lieDerivativeOnVerticalFields form
      (fun q => (b q.1,F.realCoefficientInCoordinates direct i v j p.2 q)) U W p = 0 := by
  let A := F.realCoefficientInCoordinates direct i v j p.2
  have smoothFields (a : K) := holomorphic_field_smooth_real a.val (fields a)
  have hA : DifferentiableAt ℝ A p :=
    F.realCoefficientInCoordinates_differentiableAt direct i smooth smoothFields hv hj hp
  have hB : DifferentiableAt ℝ (fun q : B × V => b q.1) p := hb.comp p differentiableAt_fst
  have d := (hB.hasFDerivAt.prodMk hA.hasFDerivAt).fderiv
  have d' := ((hasFDerivAt_const (𝕜 := ℝ) (b p.1) p).prodMk hA.hasFDerivAt).fderiv
  have hd (w : V) :
      (fderiv ℝ (fun q : B × V => (b q.1,A q)) p (0,w)).2 =
        (fderiv ℝ (fun q : B × V => (b p.1,A q)) p (0,w)).2 := by
    rw [d,d']
    rfl
  have eq := UnitaryProduct.lieDerivativeOnVerticalFields_eq
    (H := fun q => (b q.1,A q)) (H' := fun q => (b p.1,A q)) hform hU hW rfl hd
  refine eq.trans (F.preserves_fiberForm_in_coordinates direct i smooth smoothFields hv hj hp
    form ?_ symmetry (b p.1) (U p) (W p))
  intro u w
  exact (hform.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const w)

end Metric

end NonlinearHodge.PaperGeometry.ChernConnection

