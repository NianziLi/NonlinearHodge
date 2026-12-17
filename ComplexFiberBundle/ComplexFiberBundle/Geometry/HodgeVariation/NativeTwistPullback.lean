import ComplexFiberBundle.Geometry.HodgeVariation.NativePullback
noncomputable section
namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
universe u v
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier}
  {T : ComplexManifold.{v}} {J : HiggsMorphisms.Object T}
  {y : J.total.carrier}


namespace VerticalChange

variable (φ : VerticalChange D x J y) (σ : NativeLift D x) (r : NativeReconstruction J y)

def pullEnd (a : NativeVertical J y →ₗ[ℝ] NativeVertical J y) :
    NativeVertical D x →ₗ[ℝ] NativeVertical D x :=
  (φ.vert.symm.restrictScalars ℝ).toLinearMap.comp
    (a.comp (φ.vert.restrictScalars ℝ).toLinearMap)

/-- Pull back both lifts by their defining tangent equations, and
pull back the quaternionic Hermitian structure by the vertical derivative. -/
def pull : NativeReconstruction D x where
  gm := φ.lift σ r.gm
  symplectic := φ.lift σ r.symplectic
  A := φ.pullEnd r.A
  B := φ.pullEnd r.B
  metric v w := r.metric (φ.vert v) (φ.vert w)

theorem independent (σ' : NativeLift D x) : φ.pull σ' r = φ.pull σ r := by
  unfold pull
  rw [φ.lift_unique σ (φ.lift σ' r.gm) _ (φ.lift_eq σ' _),
      φ.lift_unique σ (φ.lift σ' r.symplectic) _ (φ.lift_eq σ' _)]

theorem vertA (v) : φ.vert ((φ.pull σ r).A v) = r.A (φ.vert v) := φ.vert.apply_symm_apply _

theorem vertB (v) : φ.vert ((φ.pull σ r).B v) = r.B (φ.vert v) := φ.vert.apply_symm_apply _

theorem vertReal (a : ℝ) (v : NativeVertical D x) :
    φ.vert (a • v) = a • φ.vert v := (φ.vert.restrictScalars ℝ).map_smul a v

theorem vertTwist (v) :
    φ.vert (HitchinTwist.twist (φ.pull σ r).A (φ.pull σ r).B v) =
      HitchinTwist.twist r.A r.B (φ.vert v) := by
  change φ.vert ((Real.sqrt 2)⁻¹ • (v + (φ.pull σ r).A ((φ.pull σ r).B v))) = _
  rw [φ.vertReal,map_add,φ.vertA,φ.vertB]
  rfl

theorem hyperkahler (hr : IsHyperkahlerTangent J y r.A r.B r.metric) :
    IsHyperkahlerTangent D x (φ.pull σ r).A (φ.pull σ r).B (φ.pull σ r).metric where
  add_left u v w := by change r.metric (φ.vert (u + v)) _ = _; rw [map_add,hr.add_left]; rfl
  smul_left a v w := by change r.metric (φ.vert (a • v)) _ = _; rw [φ.vertReal,hr.smul_left]; rfl
  add_right u v w := by change r.metric _ (φ.vert (v + w)) = _; rw [map_add,hr.add_right]; rfl
  smul_right a v w := by change r.metric _ (φ.vert (a • w)) = _; rw [φ.vertReal,hr.smul_right]; rfl
  symmetric v w := hr.symmetric _ _
  positive v hv := hr.positive _ ((map_ne_zero_iff φ.vert φ.vert.injective).mpr hv)
  A_square v := by apply φ.vert.injective; rw [φ.vertA,φ.vertA,hr.A_square,map_neg]
  B_square v := by apply φ.vert.injective; rw [φ.vertB,φ.vertB,hr.B_square,map_neg]
  anticommute v := by
    apply φ.vert.injective
    rw [φ.vertB,φ.vertA,hr.anticommute,map_neg,φ.vertA,φ.vertB]
  A_orthogonal v w := by
    change r.metric (φ.vert ((φ.pull σ r).A v)) (φ.vert ((φ.pull σ r).A w)) = _
    rw [φ.vertA,φ.vertA,hr.A_orthogonal]
    rfl
  B_orthogonal v w := by
    change r.metric (φ.vert ((φ.pull σ r).B v)) (φ.vert ((φ.pull σ r).B w)) = _
    rw [φ.vertB,φ.vertB,hr.B_orthogonal]
    rfl

/-- The pointwise twisted Simpson identities are natural under arbitrary
holomorphic base change. No rank assumption on the base derivative is used.
For Theorem 6.32 it remains to identify the geometric comparison and fields. -/
theorem pull_laws (hr : r.Laws)
    (hθ : ∀ μ : S.model, φ.total (D.theta x μ) = J.theta y (φ.base μ)) :
    (φ.pull σ r).Laws := by
  have hv (μ : S.model) :
      φ.vert (verticalHiggs D x μ) = verticalHiggs J y (φ.base μ) := by
    apply Subtype.ext
    exact (φ.vertical _).symm.trans (hθ μ)
  have hb (v) : (φ.pull σ r).B v = Complex.I • v := by
    apply φ.vert.injective
    rw [φ.vertB,hr.dolbeault,map_smul]
  apply ((φ.pull σ r).laws_iff_joint (φ.hyperkahler σ r hr.tangent) hb).mpr
  constructor
  · intro μ
    apply φ.vert.injective
    change φ.vert (Splittings.difference (nativeHolPart D x (φ.lift σ r.gm))
      (φ.lift σ r.gm) μ) = _
    erw [φ.holPart,φ.difference,hr.dbar,map_smul,φ.vertA,hv]
  · intro μ
    apply φ.vert.injective
    change φ.vert (Splittings.difference (φ.lift σ r.symplectic) (φ.lift σ r.gm) μ) = _
    erw [φ.difference,hr.gm_difference,φ.vertReal,map_sub,φ.vertA,φ.vertB,hv]

end VerticalChange
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
end