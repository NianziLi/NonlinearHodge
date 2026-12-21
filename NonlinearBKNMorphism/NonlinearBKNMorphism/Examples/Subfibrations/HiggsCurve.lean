import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The invariant lines of a nilpotent Higgs bundle on a curve

Use holomorphic frames over a covering family of coordinate charts.
A line is a family of subsets of the fibers with local nonvanishing
holomorphic generators. In rank two on a curve these are the proper
nonzero subbundles used in the slope test. The degree function is a
parameter, since the only degree calculation uses the given degrees
of the two summands.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve
open Filter Set Matrix Complex
open scoped Matrix Topology ComplexConjugate

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev V := Fin 2 → ℂ
abbrev Field (ι : Type*) := ι → ℂ → M
abbrev Family (S ι : Type*) := ι → S → Set V

variable {S ι : Type*} [TopologicalSpace S]

/-- Rank-two bundle in holomorphic frames. The matrix g i j sends
column coordinates in frame i to those in frame j. -/
structure Bundle (S ι : Type*) [TopologicalSpace S] where
  e : ι → OpenPartialHomeomorph S ℂ
  cover : ∀ x, ∃ i, x ∈ (e i).source
  analytic : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source →
    AnalyticAt ℂ (e j ∘ (e i).symm) (e i x)
  g : ι → ι → S → M
  identity : ∀ i x, x ∈ (e i).source → g i i x = 1
  cocycle : ∀ i j k x, x ∈ (e i).source → x ∈ (e j).source → x ∈ (e k).source →
    g j k x * g i j x = g i k x
  hol : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source → ∀ a b,
    AnalyticAt ℂ (fun z => g i j ((e i).symm z) a b) (e i x)

namespace Bundle

variable (E : Bundle S ι)

/-- Both coordinate axes define line summands. -/
def Split : Prop := ∀ i j x, x ∈ (E.e i).source → x ∈ (E.e j).source →
  E.g i j x 0 1 = 0 ∧ E.g i j x 1 0 = 0

def jac (i j : ι) (x : S) := deriv (E.e j ∘ (E.e i).symm) (E.e i x)

/-- A holomorphic endomorphism-valued one-form. -/
structure Higgs (θ : Field ι) : Prop where
  hol : ∀ i z, z ∈ (E.e i).target → ∀ a b, AnalyticAt ℂ (fun t => θ i t a b) z
  change : ∀ i j x, x ∈ (E.e i).source → x ∈ (E.e j).source →
    E.g i j x * θ i (E.e i x) = E.jac i j x • (θ j (E.e j x) * E.g i j x)

/-- A holomorphic line is specified independently of its local generators. -/
structure Line (L : Family S ι) : Prop where
  outside : ∀ i x, x ∉ (E.e i).source → L i x = ∅
  change : ∀ i j x, x ∈ (E.e i).source → x ∈ (E.e j).source →
    ∀ v, v ∈ L i x ↔ E.g i j x *ᵥ v ∈ L j x
  frame : ∀ i x, x ∈ (E.e i).source → ∃ f : ℂ → V,
    (∀ k, AnalyticAt ℂ (fun t => f t k) (E.e i x)) ∧
      ∀ᶠ y in 𝓝 x, f (E.e i y) ≠ 0 ∧
        ∀ v, v ∈ L i y ↔ ∃ a : ℂ, v = a • f (E.e i y)

def Invariant (θ : Field ι) (L : Family S ι) : Prop :=
  ∀ i x, x ∈ (E.e i).source → ∀ v ∈ L i x, θ i (E.e i x) *ᵥ v ∈ L i x

/-- Slope inequality after multiplication by the rank of the ambient bundle. -/
def Stable (degree : Family S ι → ℤ) (total : ℤ) (θ : Field ι) : Prop :=
  ∀ L, E.Line L → E.Invariant θ L → 2 * degree L < total

/-- The summand with vanishing coordinate k. -/
def axis (k : Fin 2) : Family S ι :=
  fun i x => {v | x ∈ (E.e i).source ∧ v k = 0}

abbrev first := E.axis 1
abbrev second := E.axis 0

variable {E}


theorem Split.nonzero (h : E.Split) {i j : ι} {x : S}
    (hi : x ∈ (E.e i).source) (hj : x ∈ (E.e j).source) (k : Fin 2) :
    E.g i j x k k ≠ 0 := by
  have he := congrArg (fun P : M => P k k) ((E.cocycle i j i x hi hj hi).trans
    (E.identity i x hi))
  intro hz
  obtain ⟨h₁,h₂⟩ := h i j x hi hj
  fin_cases k <;> simp at hz <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, hz] at he

private theorem coord_span (k : Fin 2) : ∃ w : V, w ≠ 0 ∧
    ∀ v : V, v k = 0 ↔ ∃ a : ℂ, v = a • w := by
  fin_cases k
  · refine ⟨![0,1], by simp, fun v => ⟨fun h => ⟨v 1,?_⟩,?_⟩⟩
    · funext i
      fin_cases i <;> simp_all
    · rintro ⟨a,rfl⟩
      simp
  · refine ⟨![1,0], by simp, fun v => ⟨fun h => ⟨v 0,?_⟩,?_⟩⟩
    · funext i
      fin_cases i <;> simp_all
    · rintro ⟨a,rfl⟩
      simp

theorem Split.axis_line (h : E.Split) (k : Fin 2) : E.Line (E.axis k) where
  outside i x hx := by ext v; simp [axis,hx]
  change i j x hi hj v := by
    have hn := h.nonzero hi hj k
    obtain ⟨h₁,h₂⟩ := h i j x hi hj
    fin_cases k <;> simp at hn <;> simp [axis,hi,hj,Matrix.mulVec,dotProduct,Fin.sum_univ_two,h₁,h₂,hn]
  frame i x hx := by
    obtain ⟨w,hw,hv⟩ := coord_span k
    refine ⟨fun _ => w, fun _ => analyticAt_const, ?_⟩
    filter_upwards [(E.e i).open_source.mem_nhds hx] with y hy
    exact ⟨hw,fun v => by simpa only [axis,mem_ofPred_eq,hy,true_and] using hv v⟩


/-- A one-form with values in Hom(L₂,L₁). -/
structure Arrow (E : Bundle S ι) where
  φ : ι → ℂ → ℂ
  hol : ∀ i z, z ∈ (E.e i).target → AnalyticAt ℂ (φ i) z
  change : ∀ i j x, x ∈ (E.e i).source → x ∈ (E.e j).source →
    E.g i j x 0 0 * φ i (E.e i x) = E.jac i j x * (φ j (E.e j x) * E.g i j x 1 1)

namespace Arrow
variable (u : E.Arrow)

def Nonzero := ∃ i x, x ∈ (E.e i).source ∧ u.φ i (E.e i x) ≠ 0

def θ : Field ι := fun i z => !![0,u.φ i z; 0,0]

theorem higgs (h : E.Split) : E.Higgs u.θ where
  hol i z hz a b := by
    fin_cases a <;> fin_cases b
    all_goals first | exact analyticAt_const | exact u.hol i z hz
  change i j x hi hj := by
    have h₂ := (h i j x hi hj).2
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [θ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h₂, u.change i j x hi hj]

theorem first_invariant : E.Invariant u.θ E.first := by
  intro i x hx v _
  exact ⟨hx,by simp [θ,Matrix.mulVec,dotProduct,Fin.sum_univ_two]⟩

def zeros := {x | ∀ i, x ∈ (E.e i).source → u.φ i (E.e i x) = 0}

theorem zero_iff (h : E.Split) {i : ι} {x : S} (hi : x ∈ (E.e i).source) :
    x ∈ u.zeros ↔ u.φ i (E.e i x) = 0 := by
  refine ⟨fun hx => hx i hi,fun hx j hj => ?_⟩
  have he := u.change j i x hj hi
  rw [hx, zero_mul, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (h.nonzero hj hi _)


/-- Isolated zeros in a single chart give analytic continuation of
the zero section on a connected curve. -/
theorem empty_interior [PreconnectedSpace S] (h : E.Split) (hu : u.Nonzero) :
    interior u.zeros = ∅ := by
  have hc : IsClosed (interior u.zeros) := by
    apply isClosed_iff_accPt.mpr
    intro x hx
    obtain ⟨i,hi⟩ := E.cover x
    have h₁ := (E.e i).continuousAt hi
    have h₂ := (E.e i).open_source.mem_nhds hi
    rcases (u.hol i _ ((E.e i).map_source hi)).eventually_eq_zero_or_eventually_ne_zero with hf|hf
    · rw [mem_interior_iff_mem_nhds]
      filter_upwards [h₂,h₁.eventually hf] with y hy hz using (u.zero_iff h hy).mpr hz
    have hn : ∀ᶠ y in 𝓝[≠] x, y ∉ u.zeros := by
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [h₂,h₁.eventually (eventually_nhdsWithin_iff.mp hf)] with y hy hz
      intro hne hy'
      exact hz (fun he => hne ((E.e i).injOn hy hi he)) ((u.zero_iff h hy).mp hy')
    obtain ⟨y,hy,hy'⟩ := ((accPt_iff_frequently_nhdsNE.mp hx).and_eventually hn).exists
    exact (hy' (interior_subset hy)).elim
  by_contra hn
  have he := IsClopen.eq_univ ⟨hc,isOpen_interior⟩ (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨i,x,hi,hφ⟩ := hu
  exact hφ ((u.zero_iff h hi).mp (interior_subset (by rw [he]; exact mem_univ x)))


private theorem eigen {i : ι} {z : ℂ} {v : V} (hv : v 1 ≠ 0) {a : ℂ}
    (he : u.θ i z *ᵥ v = a • v) : u.φ i z = 0 := by
  have h₁ := congrFun he 1
  have h₀ := congrFun he 0
  simp [θ,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv] at h₁
  simp [θ,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hv,h₁] at h₀
  exact h₀

variable [PreconnectedSpace S]

/-- Even at a zero of φ the only invariant holomorphic line is the
first summand. We continue the vanishing of the second component of
a local generator, avoiding division by φ. -/
theorem unique_line (h : E.Split) (hu : u.Nonzero) {L : Family S ι}
    (hl : E.Line L) (hin : E.Invariant u.θ L) : L = E.first := by
  funext i x
  by_cases hx : x ∈ (E.e i).source
  · obtain ⟨f,hf,he⟩ := hl.frame i x hx
    obtain ⟨hn,hs⟩ := he.self_of_nhds
    have h₁ : f (E.e i x) 1 = 0 := by
      by_contra hc
      have hi : x ∈ interior u.zeros := by
        rw [mem_interior_iff_mem_nhds]
        have hc' := (E.e i).continuousAt hx |>.eventually ((hf 1).continuousAt.eventually_ne hc)
        filter_upwards [he,hc',(E.e i).open_source.mem_nhds hx] with y hfy hy' hy
        have hm := (hfy.2 _).mpr ⟨1,(one_smul ℂ _).symm⟩
        obtain ⟨a,ha⟩ := (hfy.2 _).mp (hin i y hy _ hm)
        exact (u.zero_iff h hy).mpr (u.eigen hy' ha)
      rw [u.empty_interior h hu] at hi
      exact hi
    have h₀ : f (E.e i x) 0 ≠ 0 := by
      intro hz
      apply hn
      funext k
      fin_cases k <;> simp [h₁,hz]
    ext v
    rw [hs]
    refine ⟨?_,fun hv => ⟨v 0 / f (E.e i x) 0,?_⟩⟩
    · rintro ⟨a,rfl⟩
      exact ⟨hx,by simp [h₁]⟩
    · have hv' : v 1 = 0 := hv.2
      funext k
      fin_cases k <;> simp [h₁,hv',div_mul_cancel₀ _ h₀]
  · exact (hl.outside i x hx).trans ((h.axis_line 1).outside i x hx).symm

theorem stable (h : E.Split) (hu : u.Nonzero) (degree : Family S ι → ℤ)
    (hd : degree E.first < degree E.second) :
    E.Stable degree (degree E.first + degree E.second) u.θ := by
  intro L hl hin
  rw [u.unique_line h hu hl hin]
  linarith

end Arrow
end Bundle
end NonlinearBKNMorphism.Examples.HiggsCurve
