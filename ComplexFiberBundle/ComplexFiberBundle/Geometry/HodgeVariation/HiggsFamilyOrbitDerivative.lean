import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbitGeneral
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect

variable {P E S G ι κ η : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [SecondCountableTopology G]
    {Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The preferred chart at the identity identifies the Lie algebra with Z.
Ad is the differential of conjugation, and the bracket is d(Ad) at 1. -/
def adjointAt (H : Charts G Z η) (e : η) (g : G) : Z →L[ℂ] Z :=
  fderiv ℂ (fun x => H.c e (g * (H.c e).symm x * g⁻¹)) (H.c e 1)

def tangentBracket (H : Charts G Z η) (e : η) (u v : Z) : Z :=
  fderiv ℂ (fun x => adjointAt H e ((H.c e).symm x) v) (H.c e 1) u

/-- Use the same addition and complex scalars as the chart model in
Mathlib's semisimple Lie algebra, with the above intrinsic bracket. -/
def SemisimpleBracket (β : Z → Z → Z) : Prop :=
  letI : Bracket Z Z := ⟨β⟩
  ∃ (a : ∀ x y z, β (x+y) z = β x z + β y z)
    (b : ∀ x y z, β x (y+z) = β x y + β x z)
    (c : ∀ x, β x x = 0)
    (d : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z))
    (l : ∀ (t : ℂ) x y, β x (t • y) = t • β x y),
    letI : LieRing Z := LieRing.mk a b c d
    letI : LieAlgebra ℂ Z := LieAlgebra.mk l
    LieAlgebra.IsSemisimple ℂ Z

structure ComplexSemisimple (H : Charts G Z η) (e : η) : Prop where
  identityChart : (1 : G) ∈ (H.c e).source
  complexAtlas : ∀ i j x, x ∈ (H.c i).target → (H.c i).symm x ∈ (H.c j).source →
    DifferentiableAt ℂ ((H.c j) ∘ (H.c i).symm) x
  mult : ∀ i j k x y, x ∈ (H.c i).target → y ∈ (H.c j).target →
    (H.c i).symm x * (H.c j).symm y ∈ (H.c k).source →
    DifferentiableAt ℂ (fun q : Z × Z => H.c k ((H.c i).symm q.1 * (H.c j).symm q.2)) (x,y)
  inv : ∀ i j x, x ∈ (H.c i).target → ((H.c i).symm x)⁻¹ ∈ (H.c j).source →
    DifferentiableAt ℂ (fun q => H.c j ((H.c i).symm q)⁻¹) x
  semisimple : SemisimpleBracket (tangentBracket H e)

/-- The surface is compact, Hausdorff and without boundary; its charts have
open targets in the real plane and are chosen in the given orientation. -/
def Oriented (D : Charts S (Fin 2 → ℝ) κ) : Prop :=
  ∀ i j x, x ∈ (D.c i).target → (D.c i).symm x ∈ (D.c j).source →
    0 < LinearMap.det (fderiv ℝ ((D.c j) ∘ (D.c i).symm) x).toLinearMap

variable {m : ℕ} {U : Set (Fin m → ℂ)}
  {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}
  {K : ι → (Fin m → ℂ) × E → (Fin m → ℂ) →L[ℝ] E}
  {J : ι → (Fin m → ℂ) × E → E →L[ℝ] E}
  {Φ : ι → (Fin m → ℂ) × E → E →L[ℝ] Z}

/-- Coordinate map of the infinitesimal principal action at p, obtained by
differentiating the group orbit through p in the identity chart. -/
def infinitesimal (A : Atlas P E S G ι) (H : Charts G Z η) (e : η) (i : ι) (p : P) :=
  fderiv ℝ (fun z => A.c i (A.R ((H.c e).symm z) p)) (H.c e 1)

/-- Joint holomorphicity in the complex charts of the total space and of G,
including the group variable. In real charts on P, the right-translated
charts have identity coordinate change under the given right translation. -/
def HolomorphicAction (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : Atlas P E S G ι) (H : Charts G Z η) (U : Set (Fin m → ℂ))
    (K : ι → (Fin m → ℂ) × E → (Fin m → ℂ) →L[ℝ] E)
    (J : ι → (Fin m → ℂ) × E → E →L[ℝ] E)
    (Φ : ι → (Fin m → ℂ) × E → E →L[ℝ] Z) : Prop :=
  ∀ b ∈ U, ∀ i j k p g, p ∈ (A.c i).source → g ∈ (H.c k).source →
    A.R g p ∈ (A.c j).source →
    ∃ (C : AdaptedChart F K J Φ i (b,A.c i p))
      (C' : AdaptedChart F K J Φ j (b,A.c j (A.R g p))),
      C.chart.source ⊆ U ×ˢ (A.c i).target ∧ C'.chart.source ⊆ U ×ˢ (A.c j).target ∧
      DifferentiableAt ℂ (fun q : ((Fin m → ℂ) × F) × Z =>
        let y := C.chart.symm q.1
        C'.chart (y.1,A.c j (A.R ((H.c k).symm q.2) ((A.c i).symm y.2))))
        (C.chart (b,A.c i p), H.c k g)

/-- The two conditions on the relative Higgs form, in the real product
atlas. In chart tr(i,g), R_g is the identity from chart i by tr_inv;
its tangent map is therefore the identity in these same coordinates. -/
def PrincipalHiggs (A : Atlas P E S G ι) (H : Charts G Z η) (e : η)
    (U : Set (Fin m → ℂ)) (Φ : ι → (Fin m → ℂ) × E → E →L[ℝ] Z) : Prop :=
  ∀ b ∈ U, ∀ i x, x ∈ (A.c i).target →
    (∀ w, Φ i (b,x) (infinitesimal A H e i ((A.c i).symm x) w) = 0) ∧
    (∀ g u, Φ (A.tr i g) (b,x) u = adjointAt H e g⁻¹ (Φ i (b,x) u))

/-- Cauchy–Riemann defect of a smoothly trivialized holomorphic Higgs
family, specialized to the paper's closed oriented surface, smooth
principal bundle and holomorphic horizontal Ad-equivariant form.
The Lie algebra is represented by identity-chart coordinates on G.
The proof uses the more general variation theorem; the restrictions below
record the original domain of quantification. -/
theorem principalHiggsFamilyOrbitDerivative {e : η}
    (_surface : Oriented D) (_group : ComplexSemisimple H e)
    (pr : Principal A D H) (h : HolomorphicPair A F U K J Φ)
    (_action : HolomorphicAction F A H U K J Φ)
    (_higgs : PrincipalHiggs A H e U Φ) {b : Fin m → ℂ} (hb : b ∈ U)
    (v : Fin m → ℂ) :
    ∃ r ψ φ, BundleFlow A (orbitField K b v) r ψ φ ∧ SmoothIsotopy D r φ ∧
      ∀ p : P, ∃ i, p ∈ (A.c i).source ∧
        total K J i (b,A.c i p) (v,0) = (Complex.I • v,orbitField K b v i (A.c i p)) ∧
        ∀ u, HasDerivAt (pullPair (J i) (Φ i) b (A.c i p) (inChart A ψ i) u)
          (-defect (J i) (Φ i) b (A.c i p) v u) 0 := by
  obtain ⟨r,ψ,φ,hf,hs,_,_,eq⟩ := higgsFamilyOrbitDerivative pr h hb v
  exact ⟨r,ψ,φ,hf,hs,eq⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
