import ComplexFiberBundle.Geometry.HodgeVariation.HiggsOrbitRestriction

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open Marked Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

/-- Centered uniformizers of an orbifold. The topology is specified by
the overlaps of the open quotient maps. No family of Higgs bundles or
holomorphicity of a classifying map is included. -/
structure FiniteSlices (X : Type*) where
  I : Type u
  d : I → ℕ
  label : ∀ i, Coord (d i) → X
  U : ∀ i, Set (Coord (d i))
  op : ∀ i, IsOpen (U i)
  zero : ∀ i, 0 ∈ U i
  Γ : I → Type
  grp : ∀ i, Group (Γ i)
  finite : ∀ i, Finite (Γ i)
  act : ∀ i, Γ i → (openParam (U i) (op i)).Pts → (openParam (U i) (op i)).Pts
  identity : ∀ i, letI := grp i
                  ∀ x, act i 1 x = x
  composition : ∀ i, letI := grp i
                     ∀ g h x, act i (g * h) x = act i g (act i h x)
  hol : ∀ i g, ParamHol (openParam (U i) (op i)) (openParam (U i) (op i)) (act i g)
  origin : ∀ i g, act i g ⟨0,zero i⟩ = ⟨0,zero i⟩
  orbits : ∀ i (x y : (openParam (U i) (op i)).Pts),
    label i x.val = label i y.val ↔ ∃ g, act i g x = y
  overlaps : ∀ i j (W : Set (openParam (U i) (op i)).Pts), IsOpen W →
    IsOpen {x : (openParam (U j) (op j)).Pts |
      ∃ y ∈ W, label i y.val = label j x.val}

namespace FiniteSlices
variable {X : Type*} (O : FiniteSlices X)

abbrev dom (i : O.I) := openParam (O.U i) (O.op i)

def w (i : O.I) (z : (O.dom i).Pts) := O.label i z.val

/-- The basic maps are uniformizers and their analytic precompositions.
All coarse plots are then obtained by descent of invariant functions. -/
def maps : Plots X := fun T q =>
  ∃ (i : O.I) (a : T.Pts → (O.dom i).Pts), ParamHol T (O.dom i) a ∧ q = O.w i ∘ a

theorem uniformizer (i : O.I) : O.maps (O.dom i) (O.w i) :=
  ⟨i,id,ParamHol.ident _,rfl⟩

theorem stable : ParamStable O.maps := by
  rintro P Q _ k ⟨i,a,ha,rfl⟩ hk
  have hh := ParamHol.comp ha hk
  exact ⟨i,a ∘ k,hh,rfl⟩

theorem test {V : Set X} : PlotOpen O.maps V ↔ ∀ i, IsOpen (O.w i ⁻¹' V) := by
  refine ⟨fun h i => h _ _ (O.uniformizer i),?_⟩
  rintro h P _ ⟨i,a,ha,rfl⟩
  exact (h i).preimage ha.1

theorem quotient (i : O.I) (V : Set X) (hv : V ⊆ range (O.w i)) :
    PlotOpen O.maps V ↔ IsOpen (O.w i ⁻¹' V) := by
  rw [O.test]
  refine ⟨fun h => h i,fun h j => ?_⟩
  have he : O.w j ⁻¹' V = {x : (O.dom j).Pts |
      ∃ y ∈ O.w i ⁻¹' V, O.label i y.val = O.label j x.val} := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := hv hx
      exact ⟨y,show O.w i y ∈ V by rw [hy]; exact hx,hy⟩
    · rintro ⟨y,hy,hxy⟩
      change O.w j x ∈ V
      rw [← (show O.w i y = O.w j x from hxy)]
      exact hy
  rw [he]
  exact O.overlaps i j _ h

def chart (i : O.I) : OrbitChart O.maps (O.d i) :=
  ⟨O.U i,O.op i,O.w i,O.uniformizer i,O.Γ i,O.grp i,O.finite i,
    O.act i,O.identity i,O.composition i,O.hol i,O.orbits i,O.quotient i⟩

def center (i : O.I) : (O.dom i).Pts := ⟨0,O.zero i⟩

theorem fix (i : O.I) (g : (O.chart i).Γ) :
    (O.chart i).act g (O.center i) = O.center i := O.origin i g

theorem transfer {r : Plots X} (hr : ParamStable r)
    (hw : ∀ i, r (O.dom i) (O.w i)) {T : Parameter} {q : T.Pts → X}
    (hq : O.maps T q) : r T q := by
  obtain ⟨i,a,ha,rfl⟩ := hq
  exact hr _ T _ a (hw i) ha

theorem center_chart {x : X} (h : ∃ i, O.label i 0 = x) :
    ∃ (n : ℕ) (R : OrbitChart O.maps n), x ∈ range R.w := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨O.d i,O.chart i,O.center i,rfl⟩

end FiniteSlices

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
