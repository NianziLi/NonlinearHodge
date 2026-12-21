import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.Abel
import NonlinearBKNMorphism.Cohomology.KodairaSpencer.Extension

/-! # The Čech–Dolbeault complex of an open cover, in total degrees 0–2

A term is a family of regular sections on actual opens of `X`. Analytic
regularity and the Dolbeault operator on those sections are inputs. The
horizontal differential is constructed from restrictions; the double-complex
identities are proved below.
-/

namespace NonlinearHodge.PaperGeometry.CoverDolbeault

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- An indexed open cover of the total space of the fibration. -/
structure OpenCover (X ι : Type*) [TopologicalSpace X] where
  U : ι → Opens X
  covers : ∀ x : X, ∃ i, x ∈ U i

abbrev Raw (F : X → Type*) (V : Opens X) := (x : V) → F x.val

/-- Restrict a possibly dependent function to a smaller open. -/
def restrictFn {F : X → Type*} {U V : Opens X} (h : U ≤ V)
    (s : Raw F V) : Raw F U :=
  fun x => s ⟨x.val, h x.property⟩

/-- The submodules of admissible sections, for example smooth forms valued in
a coefficient bundle, closed under restriction. -/
structure Forms (F : X → Type*) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] where
  regular (V : Opens X) : Submodule ℂ (Raw F V)
  restrict_mem {U V : Opens X} (h : U ≤ V) (s : Raw F V) :
    s ∈ regular V → restrictFn h s ∈ regular U

variable {F : X → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]

abbrev Section (P : Forms F) (V : Opens X) := ↥(P.regular V)

def restrict (P : Forms F) {U V : Opens X} (h : U ≤ V) :
    Section P V →ₗ[ℂ] Section P U where
  toFun s := ⟨restrictFn h s.val, P.restrict_mem h s.val s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev C0 (P : Forms F) (U : OpenCover X ι) := (i : ι) → Section P (U.U i)
abbrev C1 (P : Forms F) (U : OpenCover X ι) :=
  (i j : ι) → Section P (U.U i ⊓ U.U j)
abbrev C2 (P : Forms F) (U : OpenCover X ι) :=
  (i j k : ι) → Section P ((U.U i ⊓ U.U j) ⊓ U.U k)

/-- δs on an overlap is the second section minus the first. -/
def delta0 (P : Forms F) (U : OpenCover X ι) : C0 P U →ₗ[ℂ] C1 P U where
  toFun s i j := restrict P inf_le_right (s j) - restrict P inf_le_left (s i)
  map_add' a b := by
    funext i j
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r a := by
    funext i j
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub]

theorem delta0_apply (P : Forms F) (U : OpenCover X ι) (s : C0 P U)
    (i j : ι) (x : ↥(U.U i ⊓ U.U j)) :
    ((delta0 P U s i j).val x) =
      (s j).val ⟨x.val, x.property.2⟩ - (s i).val ⟨x.val, x.property.1⟩ := rfl

/-- The alternating sum on triple intersections. -/
def delta1 (P : Forms F) (U : OpenCover X ι) : C1 P U →ₗ[ℂ] C2 P U where
  toFun c i j k :=
    restrict P (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k)
    - restrict P (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c i k)
    + restrict P inf_le_left (c i j)
  map_add' a b := by
    funext i j k
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r a := by
    funext i j k
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_sub]

theorem delta1_apply (P : Forms F) (U : OpenCover X ι) (s : C1 P U)
    (i j k : ι) (x : ↥((U.U i ⊓ U.U j) ⊓ U.U k)) :
    (delta1 P U s i j k).val x =
      (s j k).val ⟨x.val, x.property.1.2, x.property.2⟩ -
      (s i k).val ⟨x.val, x.property.1.1, x.property.2⟩ +
      (s i j).val ⟨x.val, x.property.1⟩ := rfl

theorem delta1_delta0 (P : Forms F) (U : OpenCover X ι) (s : C0 P U) :
    delta1 P U (delta0 P U s) = 0 := by
  funext i j k
  apply Subtype.ext
  funext x
  rw [delta1_apply, delta0_apply, delta0_apply, delta0_apply]
  change _ = (0 : F x.val)
  abel

variable {G H : X → Type*}
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, AddCommGroup (H x)] [∀ x, Module ℂ (H x)]

/-- The part of a complex of sheaves of regular forms used in total degree
one. These fields are the analytic hypotheses about the local differential. -/
structure DolbeaultData (P : Forms F) (Q : Forms G) (T : Forms H) where
  d0 (V : Opens X) : Section P V →ₗ[ℂ] Section Q V
  d1 (V : Opens X) : Section Q V →ₗ[ℂ] Section T V
  restrict_d0 {U V : Opens X} (h : U ≤ V) (s : Section P V) :
    restrict Q h (d0 V s) = d0 U (restrict P h s)
  restrict_d1 {U V : Opens X} (h : U ≤ V) (s : Section Q V) :
    restrict T h (d1 V s) = d1 U (restrict Q h s)
  square_zero (V : Opens X) (s : Section P V) : d1 V (d0 V s) = 0

/-- Apply a local linear map independently on each chart. -/
def chartwise {P : Forms F} {Q : Forms G} (U : OpenCover X ι)
    (d : ∀ V : Opens X, Section P V →ₗ[ℂ] Section Q V) :
    C0 P U →ₗ[ℂ] C0 Q U where
  toFun s i := d _ (s i)
  map_add' a b := funext fun i => (d (U.U i)).map_add (a i) (b i)
  map_smul' r a := funext fun i => (d (U.U i)).map_smul r (a i)

/-- Apply a local linear map on each double intersection. -/
def overlapwise {P : Forms F} {Q : Forms G} (U : OpenCover X ι)
    (d : ∀ V : Opens X, Section P V →ₗ[ℂ] Section Q V) :
    C1 P U →ₗ[ℂ] C1 Q U where
  toFun s i j := d _ (s i j)
  map_add' a b := funext fun i => funext fun j => (d (U.U i ⊓ U.U j)).map_add (a i j) (b i j)
  map_smul' r a := funext fun i => funext fun j => (d (U.U i ⊓ U.U j)).map_smul r (a i j)

/-- Concrete double complex on a cover, with coefficients evaluated on the
opens and their intersections. -/
def bicomplex {P : Forms F} {Q : Forms G} {T : Forms H}
    (U : OpenCover X ι) (D : DolbeaultData P Q T) :
    Extension.Bicomplex ℂ (C0 P U) (C1 P U) (C0 Q U)
      (C2 P U) (C1 Q U) (C0 T U) where
  delta0 := delta0 P U
  dbar0 := chartwise U D.d0
  delta10 := delta1 P U
  dbar10 := overlapwise U D.d0
  delta01 := delta0 Q U
  dbar01 := chartwise U D.d1
  cech_sq := delta1_delta0 P U
  dolbeault_sq s := funext fun i => D.square_zero (U.U i) (s i)
  commute s := by
    funext i j
    change restrict Q inf_le_right (D.d0 _ (s j)) - restrict Q inf_le_left (D.d0 _ (s i)) =
      D.d0 _ (restrict P inf_le_right (s j) - restrict P inf_le_left (s i))
    rw [D.restrict_d0, D.restrict_d0, map_sub]

end NonlinearHodge.PaperGeometry.CoverDolbeault
