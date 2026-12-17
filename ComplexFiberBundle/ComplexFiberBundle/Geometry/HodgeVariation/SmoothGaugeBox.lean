import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalProduct

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes

set_option maxHeartbeats 2400000

variable {B S P E G κ η ι Z : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [TopologicalSpace P] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {D : Charts S (Fin 2 → ℝ) κ} {A : Atlas P E S G ι} {H : Charts G Z η} {s : S}

/-- Smoothness of a map from a model space into a charted space. -/
def Into {X R M α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace R] [NormedAddCommGroup M] [NormedSpace ℝ M]
    (C : Charts R M α) (f : X → R) (x : X) : Prop :=
  ContinuousAt f x ∧ ∀ i, f x ∈ (C.c i).source → ContDiffAt ℝ ∞ ((C.c i) ∘ f) x

/-- A smooth marked relative curve coordinate, fixing the parameter. -/
structure Curve (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (D : Charts S (Fin 2 → ℝ) κ) where
  c : OpenPartialHomeomorph (B × S) (B × ℂ)
  first : ∀ p ∈ c.source, (c p).1 = p.1
  smooth : ∀ p ∈ c.source, ∀ i, p.2 ∈ (D.c i).source →
    ContDiffAt ℝ ∞ (fun q : B × (Fin 2 → ℝ) => (c (q.1,(D.c i).symm q.2)).2)
      (p.1,D.c i p.2)
  inverse : ∀ p ∈ c.target, Into D (fun q => (c.symm q).2) p

/-- Data of a single real-to-complex product chart, with an arbitrary
smooth gauge M giving the family frame relative to the fixed frame C. -/
structure Box (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (A : Atlas P E S G ι) (D : Charts S (Fin 2 → ℝ) κ) (H : Charts G Z η) (s : S) where
  C : PrincipalPatch A D H s
  L : Curve B D
  i : ι
  j : η
  W : Set (S × B)
  op : IsOpen W
  M : S × B → G
  smooth : ∀ p ∈ W, JointAt D H id M p

namespace Box

variable (R : Box B A D H s)

def toCoord (q : B × E) : B × ℂ × Z :=
  let p := (A.c R.i).symm q.2
  let x := A.π p
  (q.1,(R.L.c (q.1,x)).2,H.c R.j (R.M (x,q.1) * R.C.ρ p))

def fromCoord (q : B × ℂ × Z) : B × E :=
  let x := (R.L.c.symm (q.1,q.2.1)).2
  (q.1,A.c R.i (A.R ((R.M (x,q.1))⁻¹ * (H.c R.j).symm q.2.2) (R.C.σ x)))

def domain : Set (B × E) :=
  {q | let p := (A.c R.i).symm q.2
       let x := A.π p
       q.2 ∈ (A.c R.i).target ∧ x ∈ R.C.V ∧ (q.1,x) ∈ R.L.c.source ∧
       (x,q.1) ∈ R.W ∧ R.M (x,q.1) * R.C.ρ p ∈ (H.c R.j).source}

def image : Set (B × ℂ × Z) :=
  {q | let x := (R.L.c.symm (q.1,q.2.1)).2
       let p := A.R ((R.M (x,q.1))⁻¹ * (H.c R.j).symm q.2.2) (R.C.σ x)
       (q.1,q.2.1) ∈ R.L.c.target ∧ q.2.2 ∈ (H.c R.j).target ∧ x ∈ R.C.V ∧
       (x,q.1) ∈ R.W ∧ p ∈ (A.c R.i).source}

theorem parameter_coord (q : B × E) : (R.toCoord q).1 = q.1 := rfl

end Box
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
