import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultAffine
import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedComplexStructure

/-! # The quotient-valued operator in Definition 2.3 and Proposition 2.5 -/

noncomputable section
namespace NonlinearHodge.PaperGeometry.ComplexConnections

variable {E B : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup B] [Module ℂ B]
  (df : E →ₗ[ℂ] B) (onto : Function.Surjective df)

abbrev TangentQuotient := SplitComplexification E ⧸ LinearMap.ker (quotientProjection df)

/-- Descent of the complexified tangent projection to the quotient by
the antiholomorphic vertical tangent. -/
def quotientToBase : TangentQuotient df →ₗ[ℂ] SplitComplexification B :=
  (df.prodMap (LinearMap.id : Conj B →ₗ[ℂ] Conj B)).comp (quotientEquiv df onto).toLinearMap

theorem quotientToBase_mk (v : SplitComplexification E) :
    quotientToBase df onto ((LinearMap.ker (quotientProjection df)).mkQ v) =
      projection df v := rfl

/-- An operator whose codomain is the actual module quotient. -/
def QuotientOperator :=
  {d : Conj B →ₗ[ℂ] TangentQuotient df // ∀ b, quotientToBase df onto (d b) = (0,b)}

def quotientOperatorEquiv : QuotientOperator df onto ≃ DolbeaultOperator df where
  toFun d := ⟨(quotientEquiv df onto).toLinearMap.comp d.val,
    fun b => congrArg Prod.fst (d.property b), fun b => congrArg Prod.snd (d.property b)⟩
  invFun d := ⟨(quotientEquiv df onto).symm.toLinearMap.comp d.val, by
    intro b
    change (df (((quotientEquiv df onto) ((quotientEquiv df onto).symm (d.val b))).1),
      ((quotientEquiv df onto) ((quotientEquiv df onto).symm (d.val b))).2) = _
    rw [LinearEquiv.apply_symm_apply]
    exact Prod.ext (d.property.1 b) (d.property.2 b)⟩
  left_inv d := Subtype.ext (LinearMap.ext (fun b => (quotientEquiv df onto).symm_apply_apply _))
  right_inv d := Subtype.ext (LinearMap.ext (fun b => (quotientEquiv df onto).apply_symm_apply _))

theorem inverseImage_quotientOperator (d : QuotientOperator df onto) :
    (LinearMap.range d.val).comap (LinearMap.ker (quotientProjection df)).mkQ =
      (((quotientOperatorEquiv df onto) d).inducedSpace df onto).space := by
  ext v
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg (quotientEquiv df onto) hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (quotientEquiv df onto).injective hb⟩

section Families
universe u v
variable {X : Type u} [TopologicalSpace X]
  {E B : X → Type v} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
  {p : (x : X) → E x →ₗ[ℂ] B x}
  {T U V I : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  (F : RelativeFrames (X := X) (E := E) (B := B) p T U V I)

/-- Smooth operators in the quotient itself, with smoothness measured in
the induced quotient frames, correspond to smooth compatible tangent spaces. -/
def RelativeFrames.smoothQuotientOperatorEquiv :
    {q : (x : X) → QuotientOperator (p x) (F.surjective x) //
      F.OperatorSmooth (fun x => quotientOperatorEquiv _ (F.surjective x) (q x))} ≃
    {W // F.SpaceSmooth W} :=
  ((Equiv.piCongrRight fun x => quotientOperatorEquiv (p x) (F.surjective x)).subtypeEquiv
    (fun _ => Iff.rfl)).trans F.smoothDolbeaultEquiv

end Families
end NonlinearHodge.PaperGeometry.ComplexConnections
