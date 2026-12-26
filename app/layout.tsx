import type { Metadata } from "next";
import "./globals.css";

const SITE_URL = "https://benskott42.github.io/eml-and-one/";
const OG_IMAGE = "https://benskott42.github.io/eml-and-one/og-image.png";
const BASE_PATH = process.env.PAGES_BASE_PATH || process.env.BASE_PATH || "";
const DESCRIPTION =
  "Certified EML calculator: two keys build eml(x, y) = exp(x) − ln(y). Exact mode prints only digits its ball-arithmetic engine proves.";

export const metadata: Metadata = {
  metadataBase: new URL(SITE_URL),
  applicationName: "EML and One",
  title: "EML and One",
  description: DESCRIPTION,
  icons: {
    icon: [{ url: `${BASE_PATH}/favicon.ico`, type: "image/x-icon" }],
  },
  openGraph: {
    title: "EML and One",
    description: DESCRIPTION,
    url: SITE_URL,
    siteName: "EML and One",
    type: "website",
    images: [
      {
        url: OG_IMAGE,
        width: 1200,
        height: 630,
        alt: "EML and One certified calculator, showing e from the 1 and EML keys",
      },
    ],
  },
  twitter: {
    card: "summary_large_image",
    title: "EML and One",
    description: DESCRIPTION,
    images: [OG_IMAGE],
  },
};

export default function RootLayout({ children }: { children: React.ReactNode }) {
  return (
    <html lang="en" suppressHydrationWarning>
      <body>{children}</body>
    </html>
  );
}
