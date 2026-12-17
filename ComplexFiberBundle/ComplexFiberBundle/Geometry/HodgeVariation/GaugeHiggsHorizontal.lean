import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCurveVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}


variable {i : ι} {j : ν} {p : P} {R : Set P} {T : Set Q}
  {H : Charts G Z η} {k : η} {adjoint : Z → Z}

/-- At the compact reduction the Chern horizontal space is the
maximal complex subspace in the tangent of the reduction. -/
def Chern (A : Atlas P E S G ι) (u : FixedTensor ι E Z) (R : Set P)
    (i : ι) (p : P) (w : E) : Prop :=
  InReduction A R i p w ∧ InReduction A R i p (u.J i (A.c i p) w)

/-- Fundamental vertical curve in identity coordinates. -/
def orbit (A : Atlas P E S G ι) (H : Charts G Z η) (k : η) (p : P) (a : Z) (t : ℝ) : P :=
  A.R ((H.c k).symm (H.c k 1 + t • a)) p

/-- The Chern connection plus the Higgs form and its adjoint.
A velocity is horizontal precisely when adding the fundamental
vertical vector of Φ + Φ* gives a Chern-horizontal vector. -/
def Horizontal (A : Atlas P E S G ι) (u : FixedTensor ι E Z) (R : Set P)
    (H : Charts G Z η) (k : η) (adjoint : Z → Z) (p : P) (γ : ℝ → P) : Prop :=
  ∃ i, p ∈ (A.c i).source ∧ ∃ w d, Velocity A i p γ w ∧
    Velocity A i p (orbit A H k p (u.Φ i (A.c i p) w + adjoint (u.Φ i (A.c i p) w))) d ∧
    Chern A u R i p (w + d)

theorem tensor.chern (he : tensor A B u v e) (hi : p ∈ (A.c i).source)
    (hj : e p ∈ (B.c j).source) (hr : MapsTo e R T) {w : E} (h : Chern A u R i p w) :
    Chern B v T j (e p) (transport A B i j e p w) := by
  refine ⟨he.tangent hi hj hr h.1,?_⟩
  rw [← (he.eval hi hj w).1]
  exact he.tangent hi hj hr h.2

theorem tensor.horizontal (he : tensor A B u v e) (ha : ∀ p r, e (A.R r p) = B.R r (e p))
    (hr : MapsTo e R T) {γ : ℝ → P} (h : Horizontal A u R H k adjoint p γ) :
    Horizontal B v T H k adjoint (e p) (e ∘ γ) := by
  obtain ⟨i,hi,w,d,hw,hd,hc⟩ := h
  obtain ⟨j,hj⟩ := B.cover (e p)
  refine ⟨j,hj,_,transport A B i j e p d,he.pushed hi hj hw,?_,?_⟩
  · have hD := he.pushed hi hj hd
    have heq (a : Z) : e ∘ orbit A H k p a = orbit B H k (e p) a :=
      funext fun _ => ha _ _
    rw [heq,(he.eval hi hj w).2] at hD
    exact hD
  · rw [← map_add]
    exact he.chern hi hj hr hc

/-- Test on curves projected from the smooth principal bundle. A
fixed right translation puts the section value in the reduction. -/
def FlatAt (A : Atlas P E S G ι) (u : FixedTensor ι E Z) (R : Set P)
    (H : Charts G Z η) (k : η) (adjoint : Z → Z) (s : S → P) (y : S) : Prop :=
  ∀ (γ : ℝ → P) (p : P), A.π p = y →
    ∀ i, p ∈ (A.c i).source → ∀ w, Velocity A i p γ w →
      ∀ g, A.R g (s y) ∈ R →
        Horizontal A u R H k adjoint (A.R g (s y)) (fun t => A.R g (s (A.π (γ t))))

theorem tensor.flatAt (he : tensor A B u v e) (hi : tensor B A v u e.symm)
    (hp : ∀ p, B.π (e p) = A.π p) (ha : ∀ p r, e (A.R r p) = B.R r (e p))
    (hr : ∀ p, e p ∈ T ↔ p ∈ R) {s : S → P} {y : S}
    (h : FlatAt A u R H k adjoint s y) :
    FlatAt B v T H k adjoint (e ∘ s) y := by
  intro γ q hy j hj w hw g hg
  have hr' : A.R g (s y) ∈ R := (hr _).mp (by rw [ha]; exact hg)
  have hb (z : Q) : A.π (e.symm z) = B.π z := by rw [← hp,e.apply_symm_apply]
  obtain ⟨i,hc⟩ := A.cover (e.symm q)
  have hs := h _ _ ((hb q).trans hy) i hc _ (hi.pushed hj hc hw) g hr'
  have hf := he.horizontal ha (T := T) (fun {p} => (hr p).mpr) hs
  simpa only [ha,hb,Function.comp_def] using hf

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
