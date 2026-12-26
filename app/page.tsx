import type { Metadata } from "next";
import { EmlCalculator } from "@/components/EmlCalculator";
import { initialKeyTables } from "@/components/keyTables";
import "@/components/ti-calculator.css";

export const metadata: Metadata = {
  applicationName: "EML and One",
  title: "EML and One",
  description:
    "Certified EML calculator: two keys build eml(x, y) = exp(x) − ln(y). Exact mode prints only digits its ball-arithmetic engine proves.",
};

export default function Page() {
  return (
    <>
      <script
        dangerouslySetInnerHTML={{
          __html:
            'try{if(localStorage.getItem("eml-and-one-two-buttons")==="1")document.documentElement.classList.add("ti-two-buttons")}catch(e){}',
        }}
      />
      <EmlCalculator initialKeys={initialKeyTables()} />
    </>
  );
}
