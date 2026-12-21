import NonlinearBKNMorphism.Geometry.DolbeaultOperators.QuotientDolbeaultCorrespondence

/-! # A real horizontal splitting as reference for Proposition 2.5

The original total tangent may be purely real. Its complex reference model is
constructed here from the base and the given complex vertical tangent, using
a right inverse of the *real* tangent projection. The chartwise smooth family
result then uses the product of their frames, with no complex structure on the
total space included in the input. -/

noncomputable section
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.ComplexConnections

variable {T B V : Type*} [AddCommGroup T] [Module ℝ T]
  [AddCommGroup B] [Module ℝ B] [AddCommGroup V] [Module ℝ V]

/-- A real tangent vector decomposes into its base part and the vertical
remainder relative to a horizontal splitting. -/
def realReferenceFrame (p : T →ₗ[ℝ] B) (h : B →ₗ[ℝ] T)
    (right : ∀ b, p (h b) = b) (fiber : LinearMap.ker p ≃ₗ[ℝ] V) :
    T ≃ₗ[ℝ] B × V := by
  let residual : T →ₗ[ℝ] LinearMap.ker p :=
    (LinearMap.id - h.comp p).codRestrict _ (fun t => by
      change p (t - h (p t)) = 0
      rw [map_sub, right, sub_self])
  exact LinearEquiv.ofLinearMap (p.prod (fiber.toLinearMap.comp residual))
    ((h.comp (LinearMap.fst ℝ B V)) +
      ((LinearMap.ker p).subtype.comp (fiber.symm.toLinearMap.comp (LinearMap.snd ℝ B V))))
    (by
      apply LinearMap.ext
      intro z
      apply Prod.ext
      · change p (h z.1 + (fiber.symm z.2).val) = z.1
        rw [map_add, right, (fiber.symm z.2).property, add_zero]
      · change fiber (residual (h z.1 + (fiber.symm z.2).val)) = z.2
        apply fiber.symm.injective
        rw [LinearEquiv.symm_apply_apply]
        apply Subtype.ext
        change h z.1 + (fiber.symm z.2).val - h (p (h z.1 + (fiber.symm z.2).val)) = _
        rw [map_add, right, (fiber.symm z.2).property, add_zero]
        abel)
    (by
      apply LinearMap.ext
      intro t
      change h (p t) + (fiber.symm (fiber (residual t))).val = t
      rw [LinearEquiv.symm_apply_apply]
      change h (p t) + (t - h (p t)) = t
      abel)

theorem realReferenceFrame_fst (p : T →ₗ[ℝ] B) (h : B →ₗ[ℝ] T)
    (right : ∀ b, p (h b) = b) (fiber : LinearMap.ker p ≃ₗ[ℝ] V) (t : T) :
    (realReferenceFrame p h right fiber t).1 = p t := rfl

universe u v
variable {X : Type u} [TopologicalSpace X]
  {Bv Kv : X → Type v} [∀ x, AddCommGroup (Bv x)] [∀ x, Module ℂ (Bv x)]
  [∀ x, AddCommGroup (Kv x)] [∀ x, Module ℂ (Kv x)]
  {M H K I : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedSpace ℂ K]

/-- Base, vertical and real total charts for the reference construction.
Their domains and vector-space coordinates may all vary from chart to chart. -/
structure RealBundleFrames (Bv Kv : X → Type v)
    [∀ x, AddCommGroup (Bv x)] [∀ x, Module ℂ (Bv x)]
    [∀ x, AddCommGroup (Kv x)] [∀ x, Module ℂ (Kv x)]
    (M H K I : Type*) [TopologicalSpace M] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup K] [Module ℂ K] where
  chart : I → OpenPartialHomeomorph X M
  covers : ∀ x, ∃ i, x ∈ (chart i).source
  horizontal : (i : I) → (x : (chart i).source) → Bv x.val ≃ₗ[ℂ] H
  vertical : (i : I) → (x : (chart i).source) → Kv x.val ≃ₗ[ℂ] K

variable (F : RealBundleFrames Bv Kv M H K I)
local notation "p" => fun x : X => LinearMap.fst ℂ (Bv x) (Kv x)

def RealBundleFrames.productFrames :
    RelativeFrames (E := fun x : X => Bv x × Kv x) (B := Bv) p M H K I where
  chart := F.chart
  cover := F.covers
  tangent i x := (F.horizontal i x).prodCongr (F.vertical i x)
  base := F.horizontal
  project _ _ _ := rfl

/-- Smooth quotient splittings versus smooth compatible complex subbundles in
the real reference model. -/
def RealBundleFrames.smoothCorrespondence :=
  F.productFrames.smoothQuotientOperatorEquiv

section Brackets

variable {R : X → Type v} [∀ x, AddCommGroup (R x)] [∀ x, Module ℝ (R x)]
  [∀ x, Module ℝ (Bv x)] [∀ x, Module ℝ (Kv x)]
  (proj : (x : X) → R x →ₗ[ℝ] Bv x)
  (hor : (x : X) → Bv x →ₗ[ℝ] R x) (right : ∀ x b, proj x (hor x b) = b)
  (fiber : (x : X) → LinearMap.ker (proj x) ≃ₗ[ℝ] Kv x)

/-- Identify coordinate vectors in a real chart with the split reference
model by the inverse chart derivative followed by the real tangent splitting. -/
def RealBundleFrames.realCoordinates
    (i : I) (τ : (z : M) → M →+ R ((F.chart i).symm z)) (z : M) :
    M →+ Bv ((F.chart i).symm z) × Kv ((F.chart i).symm z) :=
  (realReferenceFrame (proj _) (hor _) (right _) (fiber _)).toLinearMap.toAddMonoidHom.comp (τ z)

omit [NormedSpace ℝ H] [NormedSpace ℝ K] in
/-- Bracket-closure equivalence for the real tangent construction, using
the operator in the actual quotient. The maps τ are the real inverse chart
derivatives; only points of each chart target are tested. -/
theorem RealBundleFrames.integrable_iff (τ : (i : I) → (z : M) → M →+ R ((F.chart i).symm z))
    (d : (x : X) → QuotientOperator (p x) (F.productFrames.surjective x)) :
    (∀ i, ChartInvolutive (F.chart i).target (F.chart i).symm
      (F.realCoordinates proj hor right fiber i (τ i)) (fun x =>
        conjugateSpace (((compatibleSpaceEquiv (p x) (F.productFrames.surjective x))
          (quotientOperatorEquiv _ (F.productFrames.surjective x) (d x))).anti))) ↔
    (∀ i, ChartInvolutive (F.chart i).target (F.chart i).symm
      (F.realCoordinates proj hor right fiber i (τ i)) (fun x =>
        (LinearMap.range (d x).val).comap (LinearMap.ker (quotientProjection (p x))).mkQ)) := by
  apply forall_congr'
  intro i
  have eq := integrable_iff_operator (F.chart i).target (F.chart i).symm
    (F.realCoordinates proj hor right fiber i (τ i)) F.productFrames.surjective
    (fun x => quotientOperatorEquiv _ (F.productFrames.surjective x) (d x))
  simpa only [inverseImage_quotientOperator] using! eq

end Brackets
end NonlinearHodge.PaperGeometry.ComplexConnections
