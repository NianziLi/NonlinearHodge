import NonlinearBKNMorphism.Geometry.AtiyahClass.CurvatureRepresentative
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.GlobalDolbeault

/-! # The global closed form with the paper's curvature components

The differential of the local correction glues, and its second Dolbeault
differential vanishes. The resulting closed form is characterized uniquely by
the KS and horizontal components in the local frames.
-/

namespace NonlinearHodge.PaperGeometry.CurvatureRepresentative.Frames

open CoverDolbeault

variable {X ι A B V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {F G H : X → Type*}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
  {U : OpenCover X ι} {P : Forms F} {Q : Forms G} {T : Forms H}
  (W : Frames U F G B V A) {D : DolbeaultData P Q T}

/-- Restricting a globally closed form with these geometric components gives
the differential of the local correction. -/
theorem toCover_of_represents (chartRule : W.Compatible D)
    {s : C0 P U} {slope : (i : ι) → U.U i → B → V} {r : GlobalDolbeault.Closed D}
    (hr : W.Represents s slope (fun x => r.val.val ⟨x, trivial⟩)) :
    (bicomplex U D).dbar0 s = GlobalDolbeault.toCover U Q r.val := by
  funext i
  apply Subtype.ext
  funext x
  exact W.local_eq_of_represents chartRule hr i x

/-- The two computed curvature components determine a unique globally
closed regular form. The gluing premise is the Čech identity for the local
differentials, deduced for tangent splittings by `glues_of_splitting_cocycle`. -/
theorem existsUnique_closed_global (chartRule : W.Compatible D) (s : C0 P U)
    (slope : (i : ι) → U.U i → B → V)
    (hglue : delta0 Q U ((bicomplex U D).dbar0 s) = 0)
    (locality : GlobalDolbeault.LocalRegularity U Q) :
    ∃! r : GlobalDolbeault.Closed D, W.Represents s slope (fun x => r.val.val ⟨x, trivial⟩) := by
  obtain ⟨r, hr, _⟩ := GlobalDolbeault.existsUnique_gluing U Q locality
    ((bicomplex U D).dbar0 s) hglue
  let R : GlobalDolbeault.Closed D :=
    ⟨r, GlobalDolbeault.closed_of_local_primitives U D s r hr.symm⟩
  refine ⟨R, ?_, ?_⟩
  · intro i x a v
    have h := congrArg (fun t : C0 Q U => (t i).val x) hr
    change W.form i x a v (r.val ⟨x.val, trivial⟩) = _
    rw [show r.val ⟨x.val, trivial⟩ = (D.d0 _ (s i)).val x from h]
    exact (chartRule.inFrame i (s i) x a v).trans
      (W.componentCurvature_eq chartRule s slope i x a v).symm
  · intro r' hr'
    apply Subtype.ext
    apply GlobalDolbeault.toCover_injective U Q
    exact (W.toCover_of_represents chartRule (r := r') hr').symm.trans hr.symm

end NonlinearHodge.PaperGeometry.CurvatureRepresentative.Frames
