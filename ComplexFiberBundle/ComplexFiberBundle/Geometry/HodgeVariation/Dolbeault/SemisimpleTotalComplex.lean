import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleSmoothReconstruction

/-! # The Betti complex structure and twist on the total tangent

Use the Gauss–Manin splitting on the source and its complex-linear
part on the target. In these splittings the twist acts by the identity
on the base and by the vertical twisting isomorphism on the kernel.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.NativeReconstruction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  (r : NativeReconstruction D x)

local notation "πR" => LinearMap.restrictScalars ℝ (TangentSequence.projection (E := D.total.model)
  (B := S.model) D.projection x)

theorem verticalPart_gm (μ : S.model) : r.verticalPart (r.gm.val μ) = 0 := by
  apply Subtype.ext
  change r.gm.val μ - r.gm.val (πR (r.gm.val μ)) = 0
  erw [r.gm.property, sub_self]

/-- The Betti complex structure uses the original complex structure of
the base on horizontal vectors and the reconstructed A on the kernel. -/
def totalA : D.total.model →ₗ[ℝ] D.total.model :=
  let projection := πR
  let H : D.total.model →ₗ[ℝ] D.total.model :=
    r.gm.val.comp ((Complex.I • (LinearMap.id : S.model →ₗ[ℝ] S.model)).comp projection)
  let K : D.total.model →ₗ[ℝ] D.total.model :=
    (LinearMap.ker πR).subtype.comp (r.A.comp r.verticalPart)
  H + K

theorem totalA_apply (v : D.total.model) :
    r.totalA v = r.gm.val (Complex.I • πR v) + (r.A (r.verticalPart v)).val := rfl

theorem totalA_projects (v : D.total.model) :
    πR (r.totalA v) = Complex.I • πR v := by
  have hz : πR (r.A (r.verticalPart v)).val = 0 := (r.A (r.verticalPart v)).property
  rw [r.totalA_apply, map_add, r.gm.property, hz, add_zero]

theorem totalA_gm (μ : S.model) :
    r.totalA (r.gm.val μ) = r.gm.val (Complex.I • μ) := by
  erw [r.totalA_apply, r.gm.property, r.verticalPart_gm, map_zero]
  exact add_zero _

theorem totalA_vertical (w : NativeVertical D x) : r.totalA w.val = (r.A w).val := by
  have hz : πR w.val = 0 := w.property
  erw [r.totalA_apply, hz, smul_zero, map_zero, zero_add, r.verticalPart_val]

theorem verticalPart_totalA (v : D.total.model) :
    r.verticalPart (r.totalA v) = r.A (r.verticalPart v) := by
  erw [r.totalA_apply, map_add, r.verticalPart_gm, zero_add, r.verticalPart_val]

/-- The coordinates determined by an arbitrary real splitting of the
tangent projection. -/
private def splitCoordinates (L : NativeLift D x) :
    D.total.model ≃ₗ[ℝ] S.model × NativeVertical D x := by
  let vert : D.total.model →ₗ[ℝ] NativeVertical D x :=
    (LinearMap.id - L.val.comp πR).codRestrict (LinearMap.ker πR) (by
      intro v
      change πR (v - L.val (πR v)) = 0
      rw [map_sub, L.property, sub_self])
  let projection := πR
  let linear : D.total.model →ₗ[ℝ] S.model × NativeVertical D x := LinearMap.prod projection vert
  refine { linear with
    invFun := fun z => L.val z.1 + z.2.val
    left_inv := ?_
    right_inv := ?_ }
  · intro v
    let u : D.total.model := L.val (πR v)
    change u + (v - u) = v
    abel
  · rintro ⟨μ,w⟩
    have hz : πR w.val = 0 := w.property
    have proj : πR (L.val μ + w.val) = μ := by erw [map_add, L.property, hz, add_zero]
    refine Prod.ext proj (Subtype.ext ?_)
    change L.val μ + w.val - L.val (πR (L.val μ + w.val)) = w.val
    rw [proj, add_sub_cancel_left]

namespace Laws

variable {r} (h : r.Laws)

include h in
theorem totalA_square (v : D.total.model) : r.totalA (r.totalA v) = -v := by
  rw [r.totalA_apply (r.totalA v), r.totalA_projects, r.verticalPart_totalA,
    smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, h.tangent.A_square]
  let u : D.total.model := r.gm.val (πR v)
  change -u + -(v - u) = -v
  abel

/-- The fiberwise twist extends to the total tangent by transporting
the Gauss–Manin lift to its complex-linear part. -/
def totalTwist : D.total.model ≃ₗ[ℝ] D.total.model :=
  ((splitCoordinates r.gm).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ S.model) h.twist)).trans
    (splitCoordinates (nativeHolPart D x r.gm)).symm

theorem totalTwist_apply (v : D.total.model) :
    h.totalTwist v =
      (nativeHolPart D x r.gm).val (πR v) + (h.twist (r.verticalPart v)).val := rfl

theorem totalTwist_projects (v : D.total.model) : πR (h.totalTwist v) = πR v := by
  have hz : πR (h.twist (r.verticalPart v)).val = 0 := (h.twist (r.verticalPart v)).property
  rw [h.totalTwist_apply, map_add, (nativeHolPart D x r.gm).property, hz, add_zero]

theorem totalTwist_gm (μ : S.model) :
    h.totalTwist (r.gm.val μ) = (nativeHolPart D x r.gm).val μ := by
  erw [h.totalTwist_apply, r.gm.property, r.verticalPart_gm, map_zero]
  exact add_zero _

theorem totalTwist_vertical (w : NativeVertical D x) :
    h.totalTwist w.val = (h.twist w).val := by
  have hz : πR w.val = 0 := w.property
  erw [h.totalTwist_apply, hz, map_zero, zero_add, r.verticalPart_val]

/-- The total twist identifies the Betti and Dolbeault complex structures. -/
theorem totalTwist_intertwines (v : D.total.model) :
    h.totalTwist (r.totalA v) = Complex.I • h.totalTwist v := by
  have hol (μ : S.model) : (nativeHolPart D x r.gm).val (Complex.I • μ) =
      Complex.I • (nativeHolPart D x r.gm).val μ :=
    (nativeComplexLift D x r.gm).val.map_smul Complex.I μ
  erw [h.totalTwist_apply, r.totalA_projects, r.verticalPart_totalA, h.twist_linear, hol,
    h.totalTwist_apply, smul_add]
  rfl

end Laws

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.NativeReconstruction
