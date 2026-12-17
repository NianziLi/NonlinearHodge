import ComplexFiberBundle.Geometry.HodgeVariation.TwistedSimpsonPullback
noncomputable section
namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier}
  {T : ComplexManifold.{u}} {J : HiggsMorphisms.Object T}
  {y : J.total.carrier}


namespace VerticalChange

/-- When the two lifts and quaternionic structures match, the
reconstruction holds exactly for the pullback of the Higgs tensor. -/
theorem matches_laws_iff (φ : VerticalChange D x J y)
    {r : NativeReconstruction J y} {s : NativeReconstruction D x}
    (hr : r.Laws) (hs : φ.Matches r s) :
    s.Laws ↔ ∀ μ : S.model, φ.total (D.theta x μ) = J.theta y (φ.base μ) := by
  rw [φ.unique_match s.gm r s hs]
  refine ⟨?_,φ.pull_laws s.gm r hr⟩
  intro h μ
  have hd := congrArg φ.vert (h.dbar μ)
  change φ.vert (Splittings.difference (nativeHolPart D x (φ.lift s.gm r.gm))
    (φ.lift s.gm r.gm) μ) =
      φ.vert (Complex.I • (φ.pull s.gm r).A (verticalHiggs D x μ)) at hd
  erw [φ.holPart,φ.difference,hr.dbar,map_smul φ.vert,φ.vertA] at hd
  have ha := smul_right_injective _ Complex.I_ne_zero hd
  have hv : φ.vert (verticalHiggs D x μ) = verticalHiggs J y (φ.base μ) := by
    have e := congrArg r.A ha
    rw [hr.tangent.A_square,hr.tangent.A_square,neg_inj] at e
    exact e.symm
  exact (φ.vertical _).trans (congrArg Subtype.val hv)

end VerticalChange
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
end