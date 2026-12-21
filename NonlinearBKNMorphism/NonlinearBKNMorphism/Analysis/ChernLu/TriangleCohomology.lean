import NonlinearBKNMorphism.Analysis.ChernLu.HyperbolicTriangulation
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The first cellular cohomology of a triangulated surface

On oriented faces the coboundary of a vertex potential is its
successive difference on edges. The boundary of a weighted sum of
faces has coefficient given by the difference of the two weights at
each edge. Closed one-cochains annihilate all such boundaries.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.HalfPlane.Triangulation

open Set Bochner Module
open scoped Manifold ContDiff Classical

/-- Every two vertices are joined by an edge path, with either orientation. -/
def Joined {X Y : Type*} (s t : Y → X) : Prop :=
  ∀ i j, Relation.EqvGen (fun x y => ∃ e, s e = x ∧ t e = y) i j

theorem Joined.constant {X Y : Type*} {s t : Y → X} (h : Joined s t)
    (f : X → ℝ) (he : ∀ e, f (s e) = f (t e)) (i j : X) : f i = f j := by
  induction h i j with
  | rel x y h => obtain ⟨e,rfl,rfl⟩ := h; exact he e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb

private theorem constant_ker {X Y Z : Type*} [Nonempty X] [Fintype X]
    [AddCommGroup Z] [Module ℝ Z] {s t : Y → X} (h : Joined s t)
    (d : (X → ℝ) →ₗ[ℝ] Z)
    (hd : ∀ f, d f = 0 ↔ ∀ e, f (s e) = f (t e)) :
    finrank ℝ (LinearMap.ker d) = 1 := by
  let u : X → ℝ := fun _ => 1
  have hx := Classical.arbitrary X
  have hu : u ≠ 0 := fun he => one_ne_zero (congrFun he hx)
  have hk : LinearMap.ker d = Submodule.span ℝ {u} := by
    refine le_antisymm (fun f hf => ?_) (Submodule.span_le.mpr ?_)
    · refine Submodule.mem_span_singleton.mpr ⟨f hx,?_⟩
      ext x
      simpa [u] using h.constant f ((hd f).mp hf) hx x
    · rintro w (rfl : w = u)
      exact (hd _).mpr fun _ => rfl
  rw [hk,finrank_span_singleton hu]

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S]
    {g : MetricTensor B S} {F V E : Type*} (A : Triangulation g F V E)

def tail (k : F × Fin 3) : V := A.vertex k

def head (k : F × Fin 3) : V := A.vertex (k.1,k.2 + 1)

def endpoint (b : Bool) (e : E) : V := A.vertex (A.sides.symm (e,b))

def adjacent (b : Bool) (e : E) : F := (A.sides.symm (e,b)).1

/-- Faces are oriented coherently along common edges, and the
primal and dual graphs are connected. -/
structure Oriented : Prop where
  reverse : ∀ (e : E) (b : Bool), A.head (A.sides.symm (e,b)) = A.endpoint (!b) e
  primal : Joined (A.endpoint true) (A.endpoint false)
  dual : Joined (A.adjacent false) (A.adjacent true)

/-- The cellular boundary of a formal linear combination of faces. -/
def boundary : (F → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun y e := y (A.adjacent false e) - y (A.adjacent true e)
  map_add' x y := by ext e; simp [add_sub_add_comm]
  map_smul' r x := by ext e; simp [mul_sub]

/-- Differences of vertex potentials in the edge orientations. -/
def difference : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun x e := x (A.endpoint true e) - x (A.endpoint false e)
  map_add' x y := by ext e; simp [add_sub_add_comm]
  map_smul' r x := by ext e; simp [mul_sub]

variable [Fintype E]

abbrev cocycles := (LinearMap.range A.boundary).dualAnnihilator

variable {A}

theorem Oriented.telescope [Fintype F] (o : A.Oriented) (x : V → ℝ) (y : F → ℝ) :
    dotProduct (A.difference x) (A.boundary y) = 0 := by
  let φ (k : F × Fin 3) := (x (A.head k) - x (A.tail k)) * y k.1
  have hφ : ∑ k, φ k = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Fin.sum_univ_three, φ, head, tail]
    change (x (A.vertex (i,1)) - x (A.vertex (i,0))) * y i +
        (x (A.vertex (i,2)) - x (A.vertex (i,1))) * y i +
        (x (A.vertex (i,0)) - x (A.vertex (i,2))) * y i = 0
    ring
  rw [← hφ, ← Equiv.sum_comp A.sides.symm φ,Fintype.sum_prod_type,dotProduct]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  simp only [φ,o.reverse,tail,Bool.not_true,Bool.not_false]
  change (x (A.endpoint true e) - x (A.endpoint false e)) *
      (y (A.adjacent false e) - y (A.adjacent true e)) =
    (x (A.endpoint false e) - x (A.endpoint true e)) * y (A.adjacent true e) +
    (x (A.endpoint true e) - x (A.endpoint false e)) * y (A.adjacent false e)
  ring

variable [Fintype F] (o : A.Oriented)

/-- The first cellular coboundary lands in the closed one-cochains. -/
def Oriented.coboundary (o : A.Oriented) : (V → ℝ) →ₗ[ℝ] A.cocycles :=
  ((dotProductEquiv ℝ E).toLinearMap.comp A.difference).codRestrict A.cocycles fun x => by
    refine (Submodule.mem_dualAnnihilator _).mpr ?_
    rintro _ ⟨y,rfl⟩
    exact o.telescope x y

theorem Oriented.coboundary_ker (o : A.Oriented) (x : V → ℝ) :
    o.coboundary x = 0 ↔ ∀ e, x (A.endpoint true e) = x (A.endpoint false e) := by
  have he : o.coboundary x = 0 ↔ dotProductEquiv ℝ E (A.difference x) = 0 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [he,map_eq_zero_iff _ (dotProductEquiv ℝ E).injective,funext_iff]
  simp [difference,sub_eq_zero]

abbrev cokernel {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] (d : X →ₗ[ℝ] Y) := Y ⧸ LinearMap.range d

private theorem rank_cokernel {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℝ X] [Module ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (d : X →ₗ[ℝ] Y) :
    finrank ℝ X + finrank ℝ (cokernel d) = finrank ℝ (LinearMap.ker d) + finrank ℝ Y := by
  have hv := d.finrank_range_add_finrank_ker
  have he := (LinearMap.range d).finrank_quotient_add_finrank
  unfold cokernel
  omega

/-- The first real cellular cohomology of this oriented triangulation. -/
abbrev Oriented.HOne (o : A.Oriented) := cokernel (Y := ↥A.cocycles) o.coboundary

theorem Oriented.euler_eq [Nonempty F] [Fintype V] (o : A.Oriented) :
    euler F V E = 2 - (finrank ℝ o.HOne : ℤ) := by
  let _ : Nonempty V := ⟨A.vertex (Classical.arbitrary F,0)⟩
  have h₀ := constant_ker (Z := ↥A.cocycles) o.primal o.coboundary o.coboundary_ker
  have h₂ := constant_ker o.dual A.boundary (by
    intro y
    rw [funext_iff]
    simp [boundary,sub_eq_zero])
  have hV := rank_cokernel (Y := ↥A.cocycles) o.coboundary
  have hF := A.boundary.finrank_range_add_finrank_ker
  have hE := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range A.boundary)
  rw [h₀,finrank_pi] at hV
  rw [h₂,finrank_pi] at hF
  rw [finrank_pi] at hE
  change _ + finrank ℝ A.cocycles = _ at hE
  unfold euler Oriented.HOne
  omega

end NonlinearBKNMorphism.ChernLu.Normal.HalfPlane.Triangulation
