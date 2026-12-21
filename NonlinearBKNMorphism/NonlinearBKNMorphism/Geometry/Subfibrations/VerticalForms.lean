import NonlinearBKNMorphism.Geometry.Subfibrations.VerticalCyclic
import NonlinearBKNMorphism.Geometry.Correspondence.SymplecticPreservation

/-!
# Local coefficient test for smooth closed relative forms

The representatives are only required on germs. Uniqueness on those
germs promotes them to coefficients on entire product charts and makes
the cyclic identities hold in every choice of smooth coefficients.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.VerticalForms

open Graphs Graphs.Hamiltonian Coupling Coupling.Global Filter
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "E" => B × V
local notation "Iₑ" => 𝓘(ℝ, B × V)


abbrev Form (P : ComplexFiberBundleOver B V X S Y) :=
  (x : X) → verticalSpace B V P.f x →ₗ[ℝ] verticalSpace B V P.f x →ₗ[ℝ] ℝ

def Reads (q : RelativeChart P) (Ω : Form P) (A : Coeff B V) (x : X) : Prop :=
  ∀ v w : verticalSpace B V P.f x,
    Ω x v w = A (q.c x) (D E E q.c x v.val).2 (D E E q.c x w.val).2

/-- Joint smoothness and vertical closedness on coordinate germs. -/
def Regular (P : ComplexFiberBundleOver B V X S Y) (Ω : Form P) : Prop :=
  ∀ q : RelativeChart P, ∀ x ∈ q.c.source, ∃ A : Coeff B V,
    ContDiffAt ℝ ∞ A (q.c x) ∧ Cyclic A (q.c x) ∧ ∀ᶠ y in 𝓝 x, Reads q Ω A y

variable [IsManifold 𝓘(ℝ,B) ∞ S] {Ω : Form P}

theorem coords_onto (q : RelativeChart P) {x : X} (hx : x ∈ q.c.source) (i : V) :
    ∃ v : verticalSpace B V P.f x, D E E q.c x v.val = (0,i) := by
  let T (z : X) := ∃ v : verticalSpace B V P.f z, D E E q.c z v.val = (0,i)
  have h (y : E) (hy : y ∈ q.c.target) : T (q.c.symm y) :=
    ⟨⟨_,q.vertical y hy i⟩,q.direct y hy _⟩
  exact (congrArg T (q.c.left_inv hx)).mp (h _ (q.c.map_source hx))

theorem Reads.unique {q : RelativeChart P} {x : X} (hx : x ∈ q.c.source)
    {A F : Coeff B V} (ha : Reads q Ω A x) (hf : Reads q Ω F x) :
    A (q.c x) = F (q.c x) := by
  ext i j
  obtain ⟨v,hv⟩ := coords_onto q hx i
  obtain ⟨w,hw⟩ := coords_onto q hx j
  have h := (ha v w).symm.trans (hf v w)
  rw [hv,hw] at h
  exact h

private theorem read_eq {q : RelativeChart P} {x : X} (hx : x ∈ q.c.source)
    {A F : Coeff B V} (ha : ∀ᶠ y in 𝓝 x, Reads q Ω A y)
    (hf : ∀ y ∈ q.c.source, Reads q Ω F y) :
    A =ᶠ[𝓝 (q.c x)] F := by
  have hy := q.c.map_source hx
  have ht : Tendsto q.c.symm (𝓝 (q.c x)) (𝓝 x) := by
    simpa only [q.c.left_inv hx] using (q.c.symm.continuousAt hy).tendsto
  filter_upwards [ht.eventually ha,q.c.open_target.eventually_mem hy] with y hy' h
  have d := hy'.unique (q.c.map_target h) (hf _ (q.c.map_target h))
  rw [q.c.right_inv h] at d
  exact d

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem reads_of_coefficients {q : RelativeChart P} {A : Coeff B V}
    (ha : SmoothProductCoefficients P Ω q.U q.e q.a q.b A) (x : X) (hx : x ∈ q.c.source) :
    ContDiffAt ℝ ∞ A (q.c x) ∧ Reads q Ω A x := by
  have hs : P.f x ∈ q.U := by
    have h : x ∈ q.e.source := hx.1
    rwa [q.tr.source_eq] at h
  have h := ha x hs (q.maps x hx) hx.2.2
  dsimp only at h
  rw [← q.read x hx] at h
  exact ⟨h.1, fun v w => by erw [q.snd x hx v.val, q.snd x hx w.val]; exact h.2 v w⟩

theorem Regular.coefficients (h : Regular P Ω) (q : RelativeChart P) :
    ∃ A, SmoothProductCoefficients P Ω q.U q.e q.a q.b A := by
  classical
  let A : Coeff B V := fun t =>
    if ht : t ∈ q.c.target then
      (h q (q.c.symm t) (q.c.map_target ht)).choose t
    else 0
  have hA (x : X) (hx : x ∈ q.c.source) : Reads q Ω A x := by
    have eq : A (q.c x) = (h q x hx).choose (q.c x) := by
      have he (z : X) (hz : z ∈ q.c.source) (e : z = x) :
          (h q z hz).choose (q.c x) = (h q x hx).choose (q.c x) := by subst z; rfl
      simp only [A,dite_eq_left (q.c.map_source hx)]
      exact he _ (q.c.map_target (q.c.map_source hx)) (q.c.left_inv hx)
    intro v w
    rw [eq]
    exact (h q x hx).choose_spec.2.2.self_of_nhds v w
  refine ⟨A,?_⟩
  intro x hs ha hb
  have he : x ∈ q.e.source := by rw [q.tr.source_eq]; exact hs
  have hx : x ∈ q.c.source := ⟨he,(q.tr.over_base _ he).symm ▸ ha,hb⟩
  dsimp only
  rw [← q.read x hx]
  obtain ⟨F,hF,_,hr⟩ := h q x hx
  refine ⟨hF.congr_of_eventuallyEq (read_eq hx hr hA).symm,?_⟩
  intro v w
  have k := hA x hx v w
  erw [q.snd x hx v.val, q.snd x hx w.val] at k
  exact k

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem regular_metric (g : FiberwiseKahlerMetric P) : Regular P g.omegaRel.form := by
  intro q x hx
  obtain ⟨A,hA⟩ := g.omegaRel.smooth q.U q.e q.tr q.a q.b
  have h := q.coefficients hA x hx
  have hs : P.f x ∈ q.U := by
    have h : x ∈ q.e.source := hx.1
    rwa [q.tr.source_eq] at h
  refine ⟨A,h.1,?_,(q.c.open_source.eventually_mem hx).mono fun _ hy =>
    (q.coefficients hA _ hy).2⟩
  have d := h.1
  rw [q.read _ hx] at d ⊢
  exact (cyclic_iff d).mpr ((g.kahler (P.f x) ⟨x,rfl⟩).2
    q.U q.e q.tr hs q.a q.b (q.maps x hx) hx.2.2 A hA)

omit [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem Regular.add {η : Form P} (h : Regular P Ω) (h' : Regular P η) :
    Regular P (fun x => Ω x + η x) := by
  intro q x hx
  obtain ⟨A,dA,cA,hA⟩ := h q x hx
  obtain ⟨F,dF,cF,hF⟩ := h' q x hx
  refine ⟨A + F,dA.add dF,?_,?_⟩
  · intro i j k
    rw [fderiv_add (dA.differentiableAt (by simp)) (dF.differentiableAt (by simp))]
    simp only [add_apply]
    linarith only [cA i j k,cF i j k]
  · filter_upwards [hA,hF] with y ha hf
    exact fun v w => congrArg₂ (· + ·) (ha v w) (hf v w)

/-- A locally represented positive form gives a fiberwise Kähler metric
with the expected value on every pair of vertical vectors. -/
def metric (P : ComplexFiberBundleOver B V X S Y) (Ω : Form P) (reg : Regular P Ω)
    (alt : ∀ x v, Ω x v v = 0)
    (inv : ∀ x v w, Ω x (P.J x v) (P.J x w) = Ω x v w)
    (pos : ∀ x v, v ≠ 0 → 0 < Ω x v (P.J x v)) : FiberwiseKahlerMetric P where
  omegaRel :=
    { form := Ω
      alternating := alt
      invariant := inv
      smooth := fun U e h a b => reg.coefficients ⟨U,e,h,a,b⟩ }
  kahler := by
    intro s x
    refine ⟨pos x.val,?_⟩
    intro U e tr hs a b ha hb A hA
    let q : RelativeChart P := ⟨U,e,tr,a,b⟩
    have hx : x.val ∈ e.source := by
      rw [tr.source_eq, Set.mem_preimage,x.property]
      exact hs
    have hx' : x.val ∈ q.c.source := by
      have h : (e x.val).1 ∈ (chartAt B a).source := by
        rw [tr.over_base _ hx,x.property]
        exact ha
      exact ⟨hx,h,hb⟩
    have h : SmoothProductCoefficients P Ω q.U q.e q.a q.b A := hA
    obtain ⟨F,_,c,he⟩ := reg q x.val hx'
    have d := read_eq hx' he fun _ hy => (reads_of_coefficients (q := q) h _ hy).2
    have ca : Cyclic A (q.c x.val) := by
      unfold Cyclic at c ⊢
      rw [← d.fderiv_eq]
      exact c
    have ha' := (reads_of_coefficients (q := q) h _ hx').1
    rw [q.read _ hx',x.property] at ha' ca
    exact (cyclic_iff ha').mp ca

end NonlinearBKNMorphism.Subfibrations.VerticalForms
