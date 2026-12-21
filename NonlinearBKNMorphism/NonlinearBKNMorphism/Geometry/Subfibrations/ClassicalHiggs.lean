import NonlinearBKNMorphism.Geometry.Subfibrations.SubbundleAtlas

/-!
# Global vector subbundle criteria

In the charts of a vector bundle inclusion, the two normal components of
the Higgs derivative are exactly the classical Dolbeault and Higgs tests.
The full real derivative gives the classical connection test. Both tests
are independent of the trivializations of the included bundle.
-/

noncomputable section
open Filter Set NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations

open Graphs Graphs.ComplexCoordinates Adapted

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    {I : TotalJ P}

namespace ImmersedFamily
local notation "D" => B × W
variable {F : ImmersedFamily I (B × W) T}
local notation "A" => B × V
open NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.DifferentialGeometry.Lemma232
open NzLean.ComplexGeometry.AssociatedBundle
open NonlinearBKNMorphism.Linearization

namespace InclusionAtlas

variable (C : InclusionAtlas (W := W) (V := V) (I := I) (T := T) F)
  {s : S} {x : T}

/-- The matrix of the linear Higgs field acts on the fiber with a minus
sign in the nonlinear convention. -/
def HiggsCoordinates (θ : HiggsTensor P) (η : S → B → V →ₗ[ℂ] V) : Prop :=
  ∀ s x, P.f (F.u x) = s → ∀ b, C.targetD s x (θ.theta (F.u x) b).val =
    (0,-(η s b) (inclusionChart (C.c s) ((C.a s).e x)))

/-- The local connection matrix in the ambient vector bundle. -/
def ConnectionCoordinates (H : Horizontal P) (L : S → B → V →ₗ[ℂ] V) : Prop :=
  ∀ s x, P.f (F.u x) = s → ∀ b, C.targetD s x (H.lift (F.u x) b) =
    (b,-(L s b) (inclusionChart (C.c s) ((C.a s).e x)))

/-- Evaluate the operators on every local section in a smooth frame. -/
def HiggsInvariant (η : S → B → V →ₗ[ℂ] V) : Prop :=
  ∀ s v (g : B → W), DifferentiableAt ℝ g (chartAt B s s) →
    delta false (fun y => C.c s y (g y)) (chartAt B s s) v ∈ C.subspace s ∧
    η s v (C.matrix s (g (chartAt B s s))) ∈ C.subspace s

def FlatInvariant (L : S → B → V →ₗ[ℂ] V) : Prop :=
  ∀ s v (g : B → W), DifferentiableAt ℝ g (chartAt B s s) →
    fderiv ℝ (fun y => C.c s y (g y)) (chartAt B s s) v +
      L s v (C.matrix s (g (chartAt B s s))) ∈ C.subspace s

theorem antiholomorphic (h : P.f (F.u x) = s) (v : D) :
    C.targetD s x ((2 : ℝ)⁻¹ • (F.du x v + I.J (F.u x) (F.du x (Complex.I • v)))) =
      (0,delta false (inclusionChart (C.c s)) ((C.a s).e x) (C.sourceD s x v)) := by
  have hc (w : A) : C.targetD s x (I.J (F.u x) w) = Complex.I • C.targetD s x w :=
    (C.e s).cr _ (C.dst s x h) w
  have ha : C.sourceD s x (Complex.I • v) = Complex.I • C.sourceD s x v :=
    (C.a s).cr _ (C.src s x h) v
  change C.targetD s x ((2 : ℝ)⁻¹ • ((F.du x v : A) +
    (I.J (F.u x) (F.du x (Complex.I • v)) : A))) = _
  have lin (a b : A) : C.targetD s x ((2 : ℝ)⁻¹ • (a + b)) =
      (2 : ℝ)⁻¹ • (C.targetD s x a + C.targetD s x b) := by rw [map_smul,map_add]
  erw [lin (F.du x v) (I.J (F.u x) (F.du x (Complex.I • v))),hc,C.along h,C.along h,ha]
  apply Prod.ext
  · simp [smul_smul]
  · change (2 : ℝ)⁻¹ • _ = (2 : ℂ)⁻¹ • _
    have he (w : V) : (2 : ℝ)⁻¹ • w = (2 : ℂ)⁻¹ • w := by
      rw [← IsScalarTower.algebraMap_smul ℂ ((2 : ℝ)⁻¹) w, map_inv₀, map_ofNat]
    exact he _

variable {θ : HiggsTensor P} {η : S → B → V →ₗ[ℂ] V}
    {H : Horizontal P} {L : S → B → V →ₗ[ℂ] V}

theorem higgs_point (hθ : C.HiggsCoordinates θ η) (h : P.f (F.u x) = s) (v : D) :
    (F.InFiber x ((2 : ℝ)⁻¹ • (F.du x v + I.J (F.u x) (F.du x (Complex.I • v)))) ∧
      F.InFiber x (θ.theta (F.u x) (F.π x v)).val) ↔
    ((C.subspace s).mkQ
      (delta false (inclusionChart (C.c s)) ((C.a s).e x) (C.sourceD s x v)) = 0 ∧
     (C.subspace s).mkQ (-(η s (C.sourceD s x v).1) (inclusionChart (C.c s) ((C.a s).e x))) = 0) := by
  erw [C.tangent h,C.tangent h,C.antiholomorphic h,hθ s x h,C.first h]
  simp only [true_and,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

theorem flat_point (hH : C.ConnectionCoordinates H L) (h : P.f (F.u x) = s) (v : D) :
    F.InFiber x (F.du x v - H.lift (F.u x) (F.π x v)) ↔
      (C.subspace s).mkQ
        (fderiv ℝ (inclusionChart (C.c s)) ((C.a s).e x) (C.sourceD s x v) +
          L s (C.sourceD s x v).1 (inclusionChart (C.c s) ((C.a s).e x))) = 0 := by
  erw [C.tangent h]
  have hd : C.targetD s x (F.du x v - H.lift (F.u x) (F.π x v)) =
      C.targetD s x (F.du x v) - C.targetD s x (H.lift (F.u x) (F.π x v)) :=
    map_sub (C.targetD s x) (F.du x v) _
  rw [hd,C.along h,hH s x h,C.first h]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,true_and,sub_neg_eq_add,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

/-- Equivalence in Example 5.14 on the whole immersed family. -/
theorem higgs_iff (hθ : C.HiggsCoordinates θ η) :
    F.IsHiggs θ ↔ C.HiggsInvariant η := by
  constructor
  · intro h s
    apply (higgs_subbundle_iff ((C.regular s).differentiableAt (by simp)) (η s)).mp
    intro v a w
    obtain ⟨x,hx,he⟩ := C.cover s w
    obtain ⟨z,hz⟩ := C.onto hx (v,a)
    have H' := (C.higgs_point hθ hx z).mp (h x z)
    rw [he,hz] at H'
    exact H'
  · intro h x z
    let s := P.f (F.u x)
    apply (C.higgs_point hθ (s := s) rfl z).mpr
    have hg := (higgs_subbundle_iff ((C.regular s).differentiableAt (by simp)) (η s)).mpr (h s)
    rw [show (C.a s).e x = (chartAt B s s, ((C.a s).e x).2) from
      Prod.ext (C.base_point (s := s) (x := x) rfl) rfl]
    exact hg (C.sourceD s x z).1 (C.sourceD s x z).2 ((C.a s).e x).2

theorem flat_iff (hH : C.ConnectionCoordinates H L) :
    F.IsFlat H ↔ C.FlatInvariant L := by
  constructor
  · intro h s
    apply (flat_subbundle_iff ((C.regular s).differentiableAt (by simp)) (L s)).mp
    intro v a w
    obtain ⟨x,hx,he⟩ := C.cover s w
    obtain ⟨z,hz⟩ := C.onto hx (v,a)
    have H' := (C.flat_point hH hx z).mp (h x z)
    rw [he,hz] at H'
    exact H'
  · intro h x z
    let s := P.f (F.u x)
    apply (C.flat_point hH (s := s) rfl z).mpr
    have hg := (flat_subbundle_iff ((C.regular s).differentiableAt (by simp)) (L s)).mpr (h s)
    rw [show (C.a s).e x = (chartAt B s s, ((C.a s).e x).2) from
      Prod.ext (C.base_point (s := s) (x := x) rfl) rfl]
    exact hg (C.sourceD s x z).1 (C.sourceD s x z).2 ((C.a s).e x).2

theorem higgs_independent (hθ : C.HiggsCoordinates θ η)
    {C' : InclusionAtlas (W := W) (V := V) (I := I) (T := T) F}
    {η' : S → B → V →ₗ[ℂ] V} (hθ' : C'.HiggsCoordinates θ η') :
    C.HiggsInvariant η ↔ C'.HiggsInvariant η' :=
  (C.higgs_iff hθ).symm.trans (C'.higgs_iff hθ')

theorem flat_independent (hH : C.ConnectionCoordinates H L)
    {C' : InclusionAtlas (W := W) (V := V) (I := I) (T := T) F}
    {L' : S → B → V →ₗ[ℂ] V} (hH' : C'.ConnectionCoordinates H L') :
    C.FlatInvariant L ↔ C'.FlatInvariant L' :=
  (C.flat_iff hH).symm.trans (C'.flat_iff hH')

end InclusionAtlas
end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
