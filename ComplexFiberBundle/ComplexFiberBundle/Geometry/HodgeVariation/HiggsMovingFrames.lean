import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalHiggsComparison
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFrameVelocities

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {P E S G ι κ η Z F : Type*}
  [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {c : κ → OpenPartialHomeomorph S ℂ}
  {H : Charts G Z η} {e : η} {u v : FixedTensor ι E Z}
  {σ τ : ℂ → P} {z : ℂ} {a b : Z} {d : OpenPartialHomeomorph S ℂ}

variable {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {j : CurveAtlas S κ} [IsTopologicalGroup G] {Q : Parameter}

set_option maxHeartbeats 2400000

/-- A refinement of a particular family at a parameter point. The chosen
sections and coefficients are restrictions of that very family. -/
structure MovingFrames {j : CurveAtlas S κ} {e : η}
    (r : Q.Pts → Subtype (stablePair A j.e H e F))
    (f : Frames Q (fun _ => P) κ Z) (o : Q.Pts) where
  family : familyIn (D := Q) (fun _ => A) (fun _ => j.e) H (fun t => (r t).val) f
  l : CurveAtlas S (κ × ℂ)
  refines : Refines j l Prod.fst
  U : FramedAtlas A l H (r o).val
  σ_eq : ∀ i, U.σ i = f.lift i.1 (i.2,o) o
  φ_eq : ∀ i z, U.φ i z = f.coeff i.1 (i.2,o) (z,o)
  domain : ∀ i z, z ∈ (l.e i).target → (z,o) ∈ f.domain i.1 (i.2,o)

omit [IsTopologicalGroup G] in
theorem moving_frames {r : Q.Pts → Subtype (stablePair A j.e H e F)}
    {f : Frames Q (fun _ => P) κ Z}
    (hf : familyIn (D := Q) (fun _ => A) (fun _ => j.e) H (fun t => (r t).val) f)
    (t : Q.Pts) :
    Nonempty (MovingFrames (j := j) r f t) := by
  let U (i : κ × ℂ) := {z : ℂ | (z,t) ∈ f.domain i.1 (i.2,t)}
  have hU (i : κ × ℂ) : IsOpen (U i) :=
    (hf.1 i.1 (i.2,t)).1.preimage (continuous_id.prodMk continuous_const)
  let C (i : κ × ℂ) := ((j.e i.1).symm.restrOpen (U i) (hU i)).symm
  have cv (x : S) : ∃ i, x ∈ (C i).source := by
    obtain ⟨i,hi⟩ := j.cover x
    exact ⟨(i,j.e i x),hi,(hf.1 i (j.e i x,t)).2 ((j.e i).map_source hi)⟩
  let l : CurveAtlas S (κ × ℂ) := ⟨C,cv,
    fun i k x hi hk => j.compatible i.1 k.1 x hi.1 hk.1⟩
  let σ (i : κ × ℂ) := f.lift i.1 (i.2,t) t
  let φ (i : κ × ℂ) := fun z => f.coeff i.1 (i.2,t) (z,t)
  refine ⟨⟨hf,l,⟨fun _ => rfl,fun _ => rfl,fun _ _ h => h.1,fun _ _ h => h.1⟩,
    ⟨σ,φ,?_,?_,?_⟩,fun _ => rfl,fun _ _ => rfl,fun _ _ hz => hz.2⟩⟩
  · intro i z hz
    have hs := frameGerm_of_family (r := r) hf (i.2,t) t (k := i.1) (z := z) hz.2
    exact ⟨⟨hz,hs.1.2⟩,hs.2⟩
  · intro i z hz
    exact jointAt_slice (hf.2.1 i.1 (i.2,t) (z,t) hz.2).2
  · intro i k x hi hk
    have hm : meets (D := Q) (X := fun _ => S) (fun _ => j.e) i.1 k.1
        (j.e i.1 x,t) := by
      change (j.e i.1).symm (j.e i.1 x) ∈ (j.e k.1).source
      rw [(j.e i.1).left_inv hi.1]
      exact hk.1
    have hd : transition (D := Q) (X := fun _ => S) (fun _ => j.e) i.1 k.1
        (j.e i.1 x,t) ∈ f.domain k.1 (k.2,t) := by
      change (j.e k.1 ((j.e i.1).symm (j.e i.1 x)),t) ∈ _
      rw [(j.e i.1).left_inv hi.1]
      exact hk.2
    obtain ⟨g,hg,he⟩ := hf.2.2 i.1 (i.2,t) k.1 (k.2,t) (j.e i.1 x,t) hi.2 hm hd
    have hc : ContinuousAt (fun z : ℂ => (z,t)) (j.e i.1 x) :=
      continuousAt_id.prodMk continuousAt_const
    exact ⟨_,jointGroupAt_slice hg,hc.eventually he⟩

namespace MovingFrames
open BundleTypes

variable {r : Q.Pts → Subtype (stablePair A j.e H e F)}
  {f : Frames Q (fun _ => P) κ Z} {o : Q.Pts}
  (M : MovingFrames (j := j) r f o) (pr : Principal A D H)

def liftAt (i : κ × ℂ) (x : S) (p : Q.Pts) :=
  f.lift i.1 (i.2,o) p (M.l.e i x)

/-- Actual right transition read from any local smooth trivialization.
The result on the overlap is the unique change of holomorphic frames. -/
def g (i k : κ × ℂ) (x : S) (p : Q.Pts) : G :=
  ((patch pr x).ρ (M.liftAt i x p))⁻¹ * (patch pr x).ρ (M.liftAt k x p)

def transitionAt (i k : κ × ℂ) (y : Loc Q) : G :=
  M.g pr i k ((M.l.e i).symm y.1) y.2

omit [IsTopologicalGroup G] in
theorem transition_eq (i k : κ × ℂ) (x : S) (hi : x ∈ (M.l.e i).source) (p : Q.Pts) :
    M.transitionAt pr i k (M.l.e i x,p) = M.g pr i k x p := by
  simp only [transitionAt,(M.l.e i).left_inv hi]

omit [IsTopologicalGroup G] in
theorem central_eq (i k : κ × ℂ) (x : S) (hk : x ∈ (M.l.e k).source) :
    M.g pr i k x o = M.U.ratio pr i (M.U.sectionAt k x) := by
  unfold FramedAtlas.ratio
  rw [M.U.projects k x hk]
  simp only [FramedAtlas.sectionAt,M.σ_eq,g,liftAt]

omit [IsTopologicalGroup G] in
theorem g_cocycle (i k m : κ × ℂ) (x : S) (p : Q.Pts) :
    M.g pr i m x p = M.g pr i k x p * M.g pr k m x p := by
  simp only [g,mul_assoc,mul_inv_cancel_left]

end MovingFrames
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
