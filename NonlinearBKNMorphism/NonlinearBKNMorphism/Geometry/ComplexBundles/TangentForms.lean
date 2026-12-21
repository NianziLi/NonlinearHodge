import NonlinearBKNMorphism.Geometry.ComplexBundles.TangentSequence

/-! # Coefficient-valued (0,1)- and (0,2)-forms in Theorem 3.5

We use conjugate-linear functions of the tangent vectors, with values in
Hom(f*TS, ker df). In finite dimensions continuity of the fiber maps is
automatic. Regularity as a section over an open set is separate.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.TangentForms

open scoped Manifold

variable {W K : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup K] [Module ℂ K]

abbrev AntiOne (W K : Type*) [AddCommGroup W] [Module ℂ W] [AddCommGroup K] [Module ℂ K] :=
  W →ₛₗ[starRingEnd ℂ] K

/-- Alternating conjugate-bilinear forms, with scalar multiplication on the values. -/
def alternating : Submodule ℂ (AntiOne W (AntiOne W K)) where
  carrier := {A | ∀ v, A v v = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro A B hA hB v
    change A v v + B v v = 0
    rw [hA, hB, add_zero]
  smul_mem' := by
    intro c A hA v
    change c • A v v = 0
    rw [hA, smul_zero]

variable {E B X S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]

abbrev Omega01 (f : X → S) (x : X) :=
  AntiOne (TangentSpace 𝓘(ℂ,E) x) (TangentSequence.Coefficient (E := E) (B := B) f x)

abbrev Omega02 (f : X → S) (x : X) :=
  ↥(alternating (W := TangentSpace 𝓘(ℂ,E) x)
    (K := TangentSequence.Coefficient (E := E) (B := B) f x))

/-- Named instances keep searches over dependent spaces of sections from
expanding the nested kernel and semilinear Hom types at every use. -/
instance oneAdd (f : X → S) (x : X) : AddCommGroup (Omega01 (E := E) (B := B) f x) :=
  inferInstanceAs (AddCommGroup (AntiOne (TangentSpace 𝓘(ℂ,E) x)
    (TangentSequence.Coefficient (E := E) (B := B) f x)))

instance oneModule (f : X → S) (x : X) : Module ℂ (Omega01 (E := E) (B := B) f x) :=
  inferInstanceAs (Module ℂ (AntiOne (TangentSpace 𝓘(ℂ,E) x)
    (TangentSequence.Coefficient (E := E) (B := B) f x)))

instance twoAdd (f : X → S) (x : X) : AddCommGroup (Omega02 (E := E) (B := B) f x) :=
  inferInstanceAs (AddCommGroup ↥(alternating (W := TangentSpace 𝓘(ℂ,E) x)
    (K := TangentSequence.Coefficient (E := E) (B := B) f x)))

instance twoModule (f : X → S) (x : X) : Module ℂ (Omega02 (E := E) (B := B) f x) :=
  inferInstanceAs (Module ℂ ↥(alternating (W := TangentSpace 𝓘(ℂ,E) x)
    (K := TangentSequence.Coefficient (E := E) (B := B) f x)))

end NonlinearHodge.PaperGeometry.TangentForms
