import NonlinearBKNMorphism.Geometry.Correspondence.PureGaugeFlat
import NonlinearBKNMorphism.Analysis.ChernLu.ToledoInvariant

/-!
# Curvature of the Toledo character in a moving local lift

We use the differential of the character, extended by zero on the
noncompact part of the Cartan decomposition. Its normalization is
specified on brackets in the Lie algebra at the identity. Invariance
of the homogeneous Kähler form and the Maurer–Cartan equation give
the curvature of the induced unitary connection on any parameter space.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Coupling.Global Coupling.Associated
open scoped Manifold ContDiff Topology

variable {G E Y V B : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A homogeneous space and a normalized infinitesimal Toledo character.
The differential is written as a real functional, so the unitary
connection is i times the real one-form used below. -/
structure ToledoCharacter (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    (η : Subfibrations.TwoForm V Y) where
  π : G → Y
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ π
  localLift : ∀ y, ∃ σ : Y → G, ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ y ∧ π ∘ σ =ᶠ[𝓝 y] id
  invariant : ∀ a : G, ∃ L : Y → Y, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ L ∧
    (∀ b, π (a * b) = L (π b)) ∧
    ∀ y v w, val η (L y) ![D V V L y v,D V V L y w] = val η y ![v,w]
  χ : E →L[ℝ] ℝ
  q : ℝ
  positive : 0 < q
  normalized : ∀ a b, χ (commutator G a b) =
    q * val η (π 1) ![D E V π 1 a,D E V π 1 b]

namespace ToledoCharacter
variable {η : Subfibrations.TwoForm V Y} (H : ToledoCharacter G E η)

def connection (f : B → G) (s v : B) : ℝ := H.χ (gaugeForm E f s v)

def curvature (f : B → G) (s v w : B) : ℝ :=
  fderiv ℝ (fun t => H.connection f t w) s v -
    fderiv ℝ (fun t => H.connection f t v) s w

variable [LieGroup 𝓘(ℝ,E) ∞ G]

theorem transport (g : G) (u v : E) :
    H.χ (commutator G (D E E (fun h : G => g⁻¹ * h) g u)
      (D E E (fun h : G => g⁻¹ * h) g v)) =
      H.q * val η (H.π g) ![D E V H.π g u,D E V H.π g v] := by
  let k : G → G := fun h => g⁻¹ * h
  have hk : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k := contMDiff_const.mul contMDiff_id
  obtain ⟨L,hL,he,hi⟩ := H.invariant g⁻¹
  have e : H.π ∘ k = L ∘ H.π := funext he
  have d (z : E) : D E V H.π 1 (D E E k g z) =
      D V V L (H.π g) (D E V H.π g z) := by
    have hr := mfderiv_comp g (H.smooth.mdifferentiable (by simp) (k g))
      (hk.mdifferentiable (by simp) g)
    rw [e,mfderiv_comp g (hL.mdifferentiable (by simp) _) (H.smooth.mdifferentiable (by simp) _)] at hr
    have hz := DFunLike.congr_fun hr.symm z
    change D E V H.π (k g) (D E E k g z) = _ at hz
    rw [show k g = 1 from inv_mul_cancel g] at hz
    exact hz
  rw [H.normalized,d,d,show H.π 1 = L (H.π g) by simpa using he g,hi]

variable [FiniteDimensional ℝ E]

theorem curvature_eq {f : B → G} {s : B} (hf : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ f s)
    (v w : B) : H.curvature f s v w = -H.q *
      val η (H.π (f s)) ![D E V H.π (f s) (D B E f s v),D E V H.π (f s) (D B E f s w)] := by
  have hd (a b : B) : fderiv ℝ (fun t => H.connection f t b) s a =
      H.χ (fderiv ℝ (fun t => gaugeForm E f t b) s a) := by
    have h := (gaugeForm_smooth hf b).differentiableAt (by simp)
    exact DFunLike.congr_fun ((H.χ.hasFDerivAt.comp s h.hasFDerivAt).fderiv) a
  rw [curvature,hd,hd,← map_sub,eq_neg_of_add_eq_zero_left (gaugeForm_flat hf v w),
    map_neg,gaugeForm_apply,gaugeForm_apply,H.transport,neg_mul]

theorem curvature_lift {f : B → Y} {σ : Y → G} {s : B}
    (hf : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,V) ∞ f s)
    (hs : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ (f s)) (he : H.π ∘ σ =ᶠ[𝓝 (f s)] id)
    (v w : B) : H.curvature (σ ∘ f) s v w = -H.q * val η (f s) ![D B V f s v,D B V f s w] := by
  have hg := hs.comp s hf
  have ho : H.π ∘ (σ ∘ f) =ᶠ[𝓝 s] f := hf.continuousAt.eventually he
  have h := ho.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,V))
  rw [mfderiv_comp s (H.smooth.mdifferentiable (by simp) _) (hg.mdifferentiableAt (by simp))] at h
  have d (z : B) : D E V H.π ((σ ∘ f) s) (D B E (σ ∘ f) s z) = D B V f s z :=
    DFunLike.congr_fun h z
  rw [H.curvature_eq hg,d,d,show H.π ((σ ∘ f) s) = f s from ho.self_of_nhds]

end ToledoCharacter
end NonlinearBKNMorphism.ChernLu.Normal
