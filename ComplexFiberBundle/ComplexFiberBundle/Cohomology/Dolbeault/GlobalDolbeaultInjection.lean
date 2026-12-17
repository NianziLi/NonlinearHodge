import ComplexFiberBundle.Geometry.DolbeaultOperators.GlobalDolbeault

/-! # Detecting equality of global Dolbeault classes on the cover -/

namespace NonlinearHodge.PaperGeometry.GlobalDolbeault

open CoverDolbeault

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable {F G H : X → Type*}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]
  {P : Forms F} {Q : Forms G} {T : Forms H}

/-- Equality of the two restricted pure Dolbeault cycles supplies a family
of local primitives. The Čech part of their total boundary is zero, so
the primitives glue to one global primitive. -/
theorem globalToTotal_injective (U : OpenCover X ι) (D : DolbeaultData P Q T)
    (locality : LocalRegularity U P) : Function.Injective (globalToTotal U D) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      intro h
      change Extension.classOf (bicomplex U D) (toCycles U D a) =
        Extension.classOf (bicomplex U D) (toCycles U D b) at h
      obtain ⟨γ, hγ⟩ := (Extension.class_eq_iff _ _ _).1 h
      have overlap : delta0 P U γ = 0 := by
        have h := congrArg (fun z : LinearMap.ker (Extension.totalOne (bicomplex U D)) => z.val.1) hγ
        change delta0 P U γ = 0 - 0 at h
        simpa using h
      have deriv : chartwise U D.d0 γ = toCover U Q b.val - toCover U Q a.val :=
        congrArg (fun z : LinearMap.ker (Extension.totalOne (bicomplex U D)) => z.val.2) hγ
      obtain ⟨t, ht, _⟩ := existsUnique_gluing U P locality γ overlap
      apply (class_eq_iff D a b).2
      refine ⟨t, toCover_injective U Q ?_⟩
      rw [← dbar_toCover, ht, deriv, map_sub]

end NonlinearHodge.PaperGeometry.GlobalDolbeault
